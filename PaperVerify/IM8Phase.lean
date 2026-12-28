import PaperVerify.IM8Prop

/-!
# th:phase, Step 2: separation across the singularity

Proof of th:phase:
* (eq:H): if `G_j = cos(kr)/(4πr) + a_j + i b_j`, then `|G₁|² − |G₂|² = (cos(kr)/(2πr)) A + B`,
  `A = a₁ − a₂`, `B = a₁² − a₂² + b₁² − b₂²` (`H_identity`);
* (eq:P): `P_± = (cos(kσ)/2π) A ± σ B`; `P₊ = rH` at `σ = r` and `P₋ = rH` at `σ = −r` (`P_eq_rH`);
* from `|P₊| + |P₋| ≤ ε`, `cos(kσ) ≥ 1/2`, `σ ≥ s₀ > 0`, `b₁ + b₂ ≥ c₀ > 0`, `|a₁ + a₂| ≤ C_a`
  we get `|W₁ − W₂| = |A + i(b₁ − b₂)| ≤ C ε` (`separation`);
* the two functions are extended from `±I` to `J` by lem:prop (`phase_step2`).

That `P_±` is holomorphic and bounded in a complex neighborhood of `J` (in the paper, from lem:analytic and the
analyticity of the chord length `σ`) is a hypothesis here.
-/

open Complex

namespace PaperVerify.IM8

/-- (eq:H). -/
theorem H_identity (c a1 a2 b1 b2 : ℝ) :
    ‖((c + a1 : ℝ) : ℂ) + b1 * I‖ ^ 2 - ‖((c + a2 : ℝ) : ℂ) + b2 * I‖ ^ 2 =
      2 * c * (a1 - a2) + (a1 ^ 2 - a2 ^ 2 + b1 ^ 2 - b2 ^ 2) := by
  have h : ∀ x y : ℝ, ‖(x : ℂ) + y * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    intro x y
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [h, h]; ring

/-- (eq:P): `P_± = rH` when `σ = ±r`. -/
theorem P_eq_rH {k r : ℝ} (hr : 0 < r) (a1 a2 b1 b2 : ℝ) :
    let c := Real.cos (k * r) / (4 * Real.pi * r)
    let H := ‖((c + a1 : ℝ) : ℂ) + b1 * I‖ ^ 2 - ‖((c + a2 : ℝ) : ℂ) + b2 * I‖ ^ 2
    let A := a1 - a2
    let B := a1 ^ 2 - a2 ^ 2 + b1 ^ 2 - b2 ^ 2
    (Real.cos (k * r) / (2 * Real.pi) * A + r * B = r * H) ∧
      (Real.cos (k * (-r)) / (2 * Real.pi) * A - (-r) * B = r * H) := by
  intro c H A B
  have hH : H = 2 * c * A + B := H_identity c a1 a2 b1 b2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc : r * (2 * c) = Real.cos (k * r) / (2 * Real.pi) := by
    simp only [c]; field_simp; ring
  constructor
  · rw [hH, mul_add, ← mul_assoc, hc]
  · rw [hH, mul_add, ← mul_assoc, hc, mul_neg, Real.cos_neg]; ring

/-- Separation estimate at a point. -/
theorem separation {cv σ s0 c0 Ca ε a1 a2 b1 b2 : ℝ} (hcv : 1 / 2 ≤ cv) (hs0 : 0 < s0)
    (hσ : s0 ≤ σ) (hc0 : 0 < c0) (hb : c0 ≤ b1 + b2) (ha : |a1 + a2| ≤ Ca)
    (hP : |cv / (2 * Real.pi) * (a1 - a2) + σ * (a1 ^ 2 - a2 ^ 2 + b1 ^ 2 - b2 ^ 2)| +
      |cv / (2 * Real.pi) * (a1 - a2) - σ * (a1 ^ 2 - a2 ^ 2 + b1 ^ 2 - b2 ^ 2)| ≤ ε) :
    ‖(((a1 - a2 : ℝ) : ℂ) + (b1 - b2 : ℝ) * I)‖ ≤
      (2 * Real.pi + (1 / (2 * s0) + Ca * (2 * Real.pi)) / c0) * ε := by
  set A := a1 - a2 with hA
  set B := a1 ^ 2 - a2 ^ 2 + b1 ^ 2 - b2 ^ 2 with hB
  set Pp := cv / (2 * Real.pi) * A + σ * B
  set Pm := cv / (2 * Real.pi) * A - σ * B
  have hpi := Real.pi_pos
  have hσ0 : 0 < σ := hs0.trans_le hσ
  have hε0 : 0 ≤ ε := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hP
  -- |A|
  have hsum : Pp + Pm = cv / Real.pi * A := by simp only [Pp, Pm]; field_simp; ring
  have hAb : |A| ≤ 2 * Real.pi * ε := by
    have h1 : |cv / Real.pi * A| ≤ ε := by
      rw [← hsum]; exact (abs_add_le _ _).trans hP
    rw [abs_mul, abs_of_pos (by positivity : 0 < cv / Real.pi)] at h1
    have h2 : 1 / (2 * Real.pi) ≤ cv / Real.pi := by
      rw [div_le_div_iff₀ (by positivity) hpi]; nlinarith
    have h3 : 1 / (2 * Real.pi) * |A| ≤ ε :=
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans h1
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at h3
    linarith
  -- |B|
  have hdiff : Pp - Pm = 2 * σ * B := by simp only [Pp, Pm]; ring
  have hBb : |B| ≤ ε / (2 * s0) := by
    have h1 : |2 * σ * B| ≤ ε := by
      rw [← hdiff]
      exact (abs_sub _ _).trans hP
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * σ)] at h1
    rw [le_div_iff₀ (by positivity)]
    have : 2 * s0 * |B| ≤ 2 * σ * |B| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  -- b₁ − b₂
  have hbpos : 0 < b1 + b2 := hc0.trans_le hb
  have hbd : b1 - b2 = (B - (a1 + a2) * A) / (b1 + b2) := by
    rw [eq_div_iff hbpos.ne']; simp only [hA, hB]; ring
  have hbb : |b1 - b2| ≤ (ε / (2 * s0) + Ca * (2 * Real.pi * ε)) / c0 := by
    rw [hbd, abs_div, abs_of_pos hbpos]
    have hnum : |B - (a1 + a2) * A| ≤ ε / (2 * s0) + Ca * (2 * Real.pi * ε) := by
      refine (abs_sub _ _).trans (add_le_add hBb ?_)
      rw [abs_mul]
      exact mul_le_mul ha hAb (abs_nonneg _) ((abs_nonneg _).trans ha)
    calc |B - (a1 + a2) * A| / (b1 + b2) ≤ (ε / (2 * s0) + Ca * (2 * Real.pi * ε)) / (b1 + b2) :=
          div_le_div_of_nonneg_right hnum hbpos.le
      _ ≤ (ε / (2 * s0) + Ca * (2 * Real.pi * ε)) / c0 :=
          div_le_div_of_nonneg_left ((abs_nonneg _).trans hnum) hc0 hb
  -- combine
  have hn : ‖(((a1 - a2 : ℝ) : ℂ) + (b1 - b2 : ℝ) * I)‖ ≤ |A| + |b1 - b2| := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs]
  have hCa : 0 ≤ Ca := (abs_nonneg _).trans ha
  calc ‖(((a1 - a2 : ℝ) : ℂ) + (b1 - b2 : ℝ) * I)‖ ≤ |A| + |b1 - b2| := hn
    _ ≤ 2 * Real.pi * ε + (ε / (2 * s0) + Ca * (2 * Real.pi * ε)) / c0 := add_le_add hAb hbb
    _ = (2 * Real.pi + (1 / (2 * s0) + Ca * (2 * Real.pi)) / c0) * ε := by field_simp; try ring

/-- The continuation in Step 2: `P₊` small on `I = [3a, 7a/2]` and `P₋` small on `−I` ⇒ both are small on
`J = [−4a, 4a]`. lem:prop is applied once to each function, each with its own constant and exponent. -/
theorem phase_step2 {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) :
    ∃ C1 C2 β1 β2 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < β1 ∧ β1 < 1 ∧ 0 < β2 ∧ β2 < 1 ∧
      ∀ (Pp Pm : ℂ → ℂ) (M₀ ε : ℝ),
        DifferentiableOn ℂ Pp (nbhd (-4 * a) (4 * a) ρ) →
        DifferentiableOn ℂ Pm (nbhd (-4 * a) (4 * a) ρ) →
        (∀ z ∈ nbhd (-4 * a) (4 * a) ρ, ‖Pp z‖ ≤ M₀ ∧ ‖Pm z‖ ≤ M₀) →
        (∀ u ∈ Set.Icc (3 * a) (7 * a / 2), ‖Pp (u : ℂ)‖ ≤ ε) →
        (∀ u ∈ Set.Icc (-(7 * a / 2)) (-(3 * a)), ‖Pm (u : ℂ)‖ ≤ ε) →
        ∀ u ∈ Set.Icc (-4 * a) (4 * a),
          ‖Pp (u : ℂ)‖ + ‖Pm (u : ℂ)‖ ≤
            C1 * M₀ ^ (1 - β1) * ε ^ β1 + C2 * M₀ ^ (1 - β2) * ε ^ β2 := by
  obtain ⟨C1, hC1, β1, hβ1, hβ1', h1⟩ :=
    lem_prop (A := -4 * a) (B := 4 * a) (a := 3 * a) (b := 7 * a / 2) (ρ := ρ)
      (by linarith) (by linarith) (by linarith) hρ
  obtain ⟨C2, hC2, β2, hβ2, hβ2', h2⟩ :=
    lem_prop (A := -4 * a) (B := 4 * a) (a := -(7 * a / 2)) (b := -(3 * a)) (ρ := ρ)
      (by linarith) (by linarith) (by linarith) hρ
  refine ⟨C1, C2, β1, β2, hC1, hC2, hβ1, hβ1', hβ2, hβ2', ?_⟩
  intro Pp Pm M₀ ε hPp hPm hM hIp hIm u hu
  exact add_le_add (h1 Pp M₀ ε hPp (fun z hz => (hM z hz).1) hIp u hu)
    (h2 Pm M₀ ε hPm (fun z hz => (hM z hz).2) hIm u hu)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.H_identity
#print axioms PaperVerify.IM8.P_eq_rH
#print axioms PaperVerify.IM8.separation
#print axioms PaperVerify.IM8.phase_step2
