import Mathlib

/-!
# First step of (d): uniform bound and uniform Hölder estimate for functions in an `H^s` ball

`V` is a finite-dimensional real inner product space (dimension `d`), `𝓕` is Mathlib's Fourier transform
(`e^{−2πi⟨x,ξ⟩}`), and the weight is `w(ξ) = 1 + ‖ξ‖²`. Let `q` be continuous and integrable, `𝓕q` continuous,
and `∫ w^s ‖𝓕q‖² ≤ M²` (integrable).
* `amgm_weight`: `0 ≤ θ`, `d < 2(s−θ)` ⇒ `∫ w^{θ/2}‖𝓕q‖ ≤ (M² + C_θ)/2`, `C_θ = ∫ w^{θ−s} < ∞`;
* **`sup_bound_fourier`**: `‖q(x)‖ ≤ (M² + C₀)/2`;
* `exp_diff_le`: `‖e^{ia} − e^{ib}‖ ≤ 2^{1−θ}|a−b|^θ` (`0 ≤ θ ≤ 1`);
* **`holder_fourier`**: `‖q(x) − q(y)‖ ≤ 2^{1−θ}(2π‖x−y‖)^θ (M² + C_θ)/2`.
For `s ≥ 2`, `d = 3` one may take `θ = 1/4`. This gives the uniform bound and the equicontinuity needed for the
compact Sobolev embedding in (d) (by Fourier inversion, in place of the Sobolev embedding).
-/

open MeasureTheory Complex FourierTransform
open scoped Real RealInnerProductSpace

namespace PaperVerify.IM8

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

theorem weight_integrable {r : ℝ} (hr : (Module.finrank ℝ V : ℝ) < 2 * r) :
    Integrable (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ (-r)) := by
  have := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := volume) (r := 2 * r) hr
  simpa [show -(2 * r) / 2 = -r by ring] using this

/-- Weighted AM–GM integral bound. -/
theorem amgm_weight {F : V → ℂ} (hF : Continuous F) {s θ M : ℝ} (hθ : 0 ≤ θ)
    (hd : (Module.finrank ℝ V : ℝ) < 2 * (s - θ))
    (hint : Integrable (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ s * ‖F ξ‖ ^ 2))
    (hM : ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖F ξ‖ ^ 2 ≤ M ^ 2) :
    Integrable (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ (θ / 2) * ‖F ξ‖) ∧
    ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ (θ / 2) * ‖F ξ‖ ≤
      (M ^ 2 + ∫ ξ : V, (1 + ‖ξ‖ ^ 2) ^ (-(s - θ))) / 2 := by
  have hw := weight_integrable (V := V) hd
  have hpt : ∀ ξ : V, (1 + ‖ξ‖ ^ 2) ^ (θ / 2) * ‖F ξ‖ ≤
      ((1 + ‖ξ‖ ^ 2) ^ s * ‖F ξ‖ ^ 2 + (1 + ‖ξ‖ ^ 2) ^ (-(s - θ))) / 2 := by
    intro ξ
    set w := 1 + ‖ξ‖ ^ 2
    have hw0 : 0 < w := by positivity
    set a := w ^ (s / 2) * ‖F ξ‖
    set b := w ^ ((θ - s) / 2)
    have hab : w ^ (θ / 2) * ‖F ξ‖ = a * b := by
      simp only [a, b]
      rw [mul_comm (w ^ (s / 2)), mul_assoc, ← Real.rpow_add hw0]; ring_nf
    have ha2 : a ^ 2 = w ^ s * ‖F ξ‖ ^ 2 := by
      simp only [a]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; norm_num
    have hb2 : b ^ 2 = w ^ (-(s - θ)) := by
      simp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; congr 1; push_cast; ring
    rw [hab, ← ha2, ← hb2]
    nlinarith [sq_nonneg (a - b)]
  have hmeas : AEStronglyMeasurable (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ (θ / 2) * ‖F ξ‖) volume := by
    refine Continuous.aestronglyMeasurable ?_
    exact (Continuous.rpow_const (by fun_prop) fun _ => Or.inl (by positivity)).mul hF.norm
  have hRint : Integrable (fun ξ : V =>
      ((1 + ‖ξ‖ ^ 2) ^ s * ‖F ξ‖ ^ 2 + (1 + ‖ξ‖ ^ 2) ^ (-(s - θ))) / 2) :=
    (hint.add hw).div_const 2
  have hLint : Integrable (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ (θ / 2) * ‖F ξ‖) :=
    hRint.mono' hmeas (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ξ)
  refine ⟨hLint, ?_⟩
  calc ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ (θ / 2) * ‖F ξ‖
      ≤ ∫ ξ, ((1 + ‖ξ‖ ^ 2) ^ s * ‖F ξ‖ ^ 2 + (1 + ‖ξ‖ ^ 2) ^ (-(s - θ))) / 2 :=
        integral_mono hLint hRint hpt
    _ = ((∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖F ξ‖ ^ 2) + ∫ ξ : V, (1 + ‖ξ‖ ^ 2) ^ (-(s - θ))) / 2 := by
        rw [integral_div, integral_add hint hw]
    _ ≤ (M ^ 2 + ∫ ξ : V, (1 + ‖ξ‖ ^ 2) ^ (-(s - θ))) / 2 := by linarith

theorem exp_diff_le (a b : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ‖Complex.exp (↑a * I) - Complex.exp (↑b * I)‖ ≤ 2 ^ (1 - θ) * |a - b| ^ θ := by
  have e : Complex.exp (↑a * I) - Complex.exp (↑b * I) =
      Complex.exp (↑b * I) * (Complex.exp (I * ↑(a - b)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  have hn : ‖Complex.exp (↑a * I) - Complex.exp (↑b * I)‖ = ‖Complex.exp (I * ↑(a - b)) - 1‖ := by
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hn]
  have hle1 : ‖Complex.exp (I * ↑(a - b)) - 1‖ ≤ |a - b| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b); simpa [Real.norm_eq_abs] using this
  have hle2 : ‖Complex.exp (I * ↑(a - b)) - 1‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp (I * ↑(a - b))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num
  set N := ‖Complex.exp (I * ↑(a - b)) - 1‖
  set x := |a - b|
  have hN0 : 0 ≤ N := norm_nonneg _
  have hx0 : 0 ≤ x := abs_nonneg _
  -- N = N^θ N^{1−θ} ≤ x^θ 2^{1−θ}
  have hsplit : N = N ^ θ * N ^ (1 - θ) := by
    rcases eq_or_lt_of_le hN0 with h | h
    · rw [← h]
      rcases eq_or_lt_of_le h0 with h' | h'
      · rw [← h']; simp
      · rw [Real.zero_rpow h'.ne']; simp
    · rw [← Real.rpow_add h]; simp
  rw [hsplit, mul_comm]
  exact mul_le_mul (Real.rpow_le_rpow hN0 hle2 (by linarith))
    (Real.rpow_le_rpow hN0 hle1 h0) (Real.rpow_nonneg hN0 _) (by positivity)

variable {q : V → ℂ}

theorem inv_rep (hq : Continuous q) (hqi : Integrable q) (hFi : Integrable (𝓕 q)) (x : V) :
    q x = ∫ ξ, Complex.exp (↑(2 * π * ⟪ξ, x⟫) * I) • 𝓕 q ξ := by
  rw [← Real.fourierInv_eq', hq.fourierInv_fourier_eq hqi hFi]

theorem sup_bound_fourier (hq : Continuous q) (hqi : Integrable q) (hF : Continuous (𝓕 q))
    {s M : ℝ} (hd : (Module.finrank ℝ V : ℝ) < 2 * s)
    (hint : Integrable (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 q ξ‖ ^ 2))
    (hM : ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 q ξ‖ ^ 2 ≤ M ^ 2) (x : V) :
    ‖q x‖ ≤ (M ^ 2 + ∫ ξ : V, (1 + ‖ξ‖ ^ 2) ^ (-(s - 0))) / 2 := by
  obtain ⟨hI, hB⟩ := amgm_weight hF le_rfl (by simpa using hd) hint hM
  have e0 : (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ ((0 : ℝ) / 2) * ‖𝓕 q ξ‖) = fun ξ => ‖𝓕 q ξ‖ := by
    funext ξ; simp
  rw [e0] at hI hB
  have hFi : Integrable (𝓕 q) := (integrable_norm_iff hF.aestronglyMeasurable).mp hI
  rw [inv_rep hq hqi hFi x]
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) hB)
  congr 1; funext ξ
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem phase_diff_bound {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x y ξ : V) :
    ‖Complex.exp (↑(2 * π * ⟪ξ, x⟫) * I) - Complex.exp (↑(2 * π * ⟪ξ, y⟫) * I)‖ ≤
      2 ^ (1 - θ) * (2 * π * ‖x - y‖) ^ θ * (1 + ‖ξ‖ ^ 2) ^ (θ / 2) := by
  have hw : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hab : |2 * π * ⟪ξ, x⟫ - 2 * π * ⟪ξ, y⟫| ≤ 2 * π * ‖x - y‖ * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have e : 2 * π * ⟪ξ, x⟫ - 2 * π * ⟪ξ, y⟫ = 2 * π * ⟪ξ, x - y⟫ := by
      rw [inner_sub_right]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    have hin : |⟪ξ, x - y⟫| ≤ ‖x - y‖ * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
      calc |⟪ξ, x - y⟫| ≤ ‖ξ‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
        _ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ = ‖x - y‖ * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := mul_comm _ _
    calc 2 * π * |⟪ξ, x - y⟫| ≤ 2 * π * (‖x - y‖ * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hin (by positivity : (0:ℝ) ≤ 2 * π)
      _ = 2 * π * ‖x - y‖ * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by ring
  have h2 : (2 * π * ‖x - y‖ * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ θ =
      (2 * π * ‖x - y‖) ^ θ * (1 + ‖ξ‖ ^ 2) ^ (θ / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hfin : |2 * π * ⟪ξ, x⟫ - 2 * π * ⟪ξ, y⟫| ^ θ ≤
      (2 * π * ‖x - y‖) ^ θ * (1 + ‖ξ‖ ^ 2) ^ (θ / 2) := by
    rw [← h2]; exact Real.rpow_le_rpow (abs_nonneg _) hab hθ0
  calc _ ≤ 2 ^ (1 - θ) * |2 * π * ⟪ξ, x⟫ - 2 * π * ⟪ξ, y⟫| ^ θ := exp_diff_le _ _ hθ0 hθ1
    _ ≤ 2 ^ (1 - θ) * ((2 * π * ‖x - y‖) ^ θ * (1 + ‖ξ‖ ^ 2) ^ (θ / 2)) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = _ := by ring

theorem phase_integrable {F : V → ℂ} (hFi : Integrable F) (x : V) :
    Integrable (fun ξ => Complex.exp (↑(2 * π * ⟪ξ, x⟫) * I) • F ξ) := by
  have hm : Measurable (fun ξ : V => Complex.exp (↑(2 * π * ⟪ξ, x⟫) * I)) := by
    refine Complex.measurable_exp.comp (Measurable.mul_const ?_ _)
    exact Complex.measurable_ofReal.comp (measurable_const.mul (measurable_id.inner measurable_const))
  refine hFi.norm.mono' (hm.aestronglyMeasurable.smul hFi.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Uniform Hölder estimate**. -/
theorem holder_fourier (hq : Continuous q) (hqi : Integrable q) (hF : Continuous (𝓕 q))
    {s θ M : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hd : (Module.finrank ℝ V : ℝ) < 2 * (s - θ))
    (hint : Integrable (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 q ξ‖ ^ 2))
    (hM : ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 q ξ‖ ^ 2 ≤ M ^ 2) (x y : V) :
    ‖q x - q y‖ ≤ 2 ^ (1 - θ) * (2 * π * ‖x - y‖) ^ θ *
      ((M ^ 2 + ∫ ξ : V, (1 + ‖ξ‖ ^ 2) ^ (-(s - θ))) / 2) := by
  have hd0 : (Module.finrank ℝ V : ℝ) < 2 * (s - 0) := by linarith
  obtain ⟨hI0, -⟩ := amgm_weight hF le_rfl hd0 hint hM
  have e0 : (fun ξ : V => (1 + ‖ξ‖ ^ 2) ^ ((0 : ℝ) / 2) * ‖𝓕 q ξ‖) = fun ξ => ‖𝓕 q ξ‖ := by
    funext ξ; simp
  rw [e0] at hI0
  have hFi : Integrable (𝓕 q) := (integrable_norm_iff hF.aestronglyMeasurable).mp hI0
  obtain ⟨hIθ, hBθ⟩ := amgm_weight hF hθ0 hd hint hM
  rw [inv_rep hq hqi hFi x, inv_rep hq hqi hFi y,
    ← integral_sub (phase_integrable hFi x) (phase_integrable hFi y)]
  set K := 2 ^ (1 - θ) * (2 * π * ‖x - y‖) ^ θ with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ ξ, ‖Complex.exp (↑(2 * π * ⟪ξ, x⟫) * I) • 𝓕 q ξ -
      Complex.exp (↑(2 * π * ⟪ξ, y⟫) * I) • 𝓕 q ξ‖ ≤
      K * ((1 + ‖ξ‖ ^ 2) ^ (θ / 2) * ‖𝓕 q ξ‖) := by
    intro ξ
    rw [← sub_smul, norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (phase_diff_bound hθ0 hθ1 x y ξ) (norm_nonneg _)
  refine (norm_integral_le_of_norm_le (hIθ.const_mul K) (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hBθ hK0

end PaperVerify.IM8

#print axioms PaperVerify.IM8.amgm_weight
#print axioms PaperVerify.IM8.sup_bound_fourier
#print axioms PaperVerify.IM8.holder_fourier
