import PaperVerify.IM8Phase
import PaperVerify.IM8PatchGlobal

/-!
# th:phase, Step 2: full form along a line

`a_j, y_j` (the extensions of `Re W_j`, `Im W_j`) and `σ` are holomorphic on `|u| < ρ`.
`P_±(u) = cos(kσ)/(2π)(a₁−a₂) ± [σ(a₁²−a₂²+y₁²−y₂²) + (y₁−y₂) sin(kσ)/(2π)]`,
as in (eq:P) (after substituting `b_j = sin(kσ)/(4πσ) + y_j`, `σB` has no singularity, so the extension of the
`sin` quotient needs no separate discussion).
**`phase_line`**: `|H| ≤ Kε` on `±I` ⇒ `|W₁−W₂| ≤ Cε^β` on `[a,2a]`, with `C, β` independent of the functions.
-/

open Metric Set

namespace PaperVerify.IM8

theorem norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  have h1 := Complex.norm_exp_le_exp_norm (z * Complex.I)
  have h2 := Complex.norm_exp_le_exp_norm (-z * Complex.I)
  have e1 : ‖z * Complex.I‖ = ‖z‖ := by simp
  have e2 : ‖-z * Complex.I‖ = ‖z‖ := by simp
  rw [e1] at h1; rw [e2] at h2
  unfold Complex.cos
  rw [norm_div]
  have h3 := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this, div_le_iff₀ two_pos]; linarith

theorem norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have h1 := Complex.norm_exp_le_exp_norm (z * Complex.I)
  have h2 := Complex.norm_exp_le_exp_norm (-z * Complex.I)
  have e1 : ‖z * Complex.I‖ = ‖z‖ := by simp
  have e2 : ‖-z * Complex.I‖ = ‖z‖ := by simp
  rw [e1] at h1; rw [e2] at h2
  unfold Complex.sin
  rw [norm_div, norm_mul, Complex.norm_I, mul_one]
  have h3 := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this, div_le_iff₀ two_pos]; linarith

/-- `P_±`; `e = ±1`. -/
noncomputable def PP (k : ℝ) (e : ℂ) (σ a1 a2 y1 y2 : ℂ) : ℂ :=
  Complex.cos (k * σ) / (2 * Real.pi) * (a1 - a2) +
    e * (σ * (a1 ^ 2 - a2 ^ 2 + y1 ^ 2 - y2 ^ 2) + (y1 - y2) * Complex.sin (k * σ) / (2 * Real.pi))

/-- The total field in real form: `G = (cos kr + i sin kr)/(4πr) + a + iy`. -/
noncomputable def GG (k r a y : ℝ) : ℂ :=
  ((Real.cos (k * r) / (4 * Real.pi * r) + a : ℝ) : ℂ) +
    ((Real.sin (k * r) / (4 * Real.pi * r) + y : ℝ) : ℂ) * Complex.I

theorem PP_real (k : ℝ) (e : ℝ) {r : ℝ} (hr : 0 < r) (s : ℝ) (hs : s = r ∨ s = -r) (a1 a2 y1 y2 : ℝ) :
    PP k e s a1 a2 y1 y2 =
      ((Real.cos (k * r) / (2 * Real.pi) * (a1 - a2) + e * (s * (a1 ^ 2 - a2 ^ 2 +
        (Real.sin (k * r) / (4 * Real.pi * r) + y1) ^ 2 -
        (Real.sin (k * r) / (4 * Real.pi * r) + y2) ^ 2)) : ℝ) : ℂ) := by
  have hpi := Real.pi_ne_zero
  have h1 : Complex.cos ((k : ℂ) * (s : ℂ)) = ((Real.cos (k * r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
    rcases hs with h | h
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  have h2 : Complex.sin ((k : ℂ) * (s : ℂ)) = ((s / r * Real.sin (k * r) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    rcases hs with h | h
    · rw [h, div_self hr.ne', one_mul]
    · rw [h, mul_neg, Real.sin_neg, neg_div, div_self hr.ne']; ring_nf
  unfold PP
  rw [h1, h2]
  have h3 : Real.cos (k * r) / (2 * Real.pi) * (a1 - a2) + e * (s * (a1 ^ 2 - a2 ^ 2 +
        (Real.sin (k * r) / (4 * Real.pi * r) + y1) ^ 2 -
        (Real.sin (k * r) / (4 * Real.pi * r) + y2) ^ 2)) =
      Real.cos (k * r) / (2 * Real.pi) * (a1 - a2) + e * (s * (a1 ^ 2 - a2 ^ 2 + y1 ^ 2 - y2 ^ 2) +
        (y1 - y2) * (s / r * Real.sin (k * r)) / (2 * Real.pi)) := by
    field_simp; ring
  rw [h3]; push_cast; ring

theorem GG_H (k : ℝ) {r : ℝ} (hr : 0 < r) (a1 a2 y1 y2 : ℝ) :
    PP k 1 r a1 a2 y1 y2 = ((r * (‖GG k r a1 y1‖ ^ 2 - ‖GG k r a2 y2‖ ^ 2) : ℝ) : ℂ) ∧
    PP k (-1) ((-r : ℝ) : ℂ) a1 a2 y1 y2 = ((r * (‖GG k r a1 y1‖ ^ 2 - ‖GG k r a2 y2‖ ^ 2) : ℝ) : ℂ) := by
  have h := P_eq_rH (k := k) hr a1 a2 (Real.sin (k * r) / (4 * Real.pi * r) + y1)
    (Real.sin (k * r) / (4 * Real.pi * r) + y2)
  have h1 := PP_real k 1 hr r (Or.inl rfl) a1 a2 y1 y2
  have h2 := PP_real k (-1) hr (-r) (Or.inr rfl) a1 a2 y1 y2
  rw [Complex.ofReal_one] at h1
  rw [Complex.ofReal_neg, Complex.ofReal_one] at h2
  constructor
  · rw [h1]; congr 1; unfold GG; rw [← h.1]; ring
  · rw [h2]; congr 1; unfold GG; rw [← h.1]; ring

theorem PP_diff (k : ℝ) (e : ℂ) {S : Set ℂ} {σ a1 a2 y1 y2 : ℂ → ℂ} (hσ : DifferentiableOn ℂ σ S)
    (h1 : DifferentiableOn ℂ a1 S) (h2 : DifferentiableOn ℂ a2 S) (h3 : DifferentiableOn ℂ y1 S)
    (h4 : DifferentiableOn ℂ y2 S) :
    DifferentiableOn ℂ (fun u => PP k e (σ u) (a1 u) (a2 u) (y1 u) (y2 u)) S := by
  unfold PP
  have hc : DifferentiableOn ℂ (fun u => Complex.cos (k * σ u)) S := (hσ.const_mul _).ccos
  have hs : DifferentiableOn ℂ (fun u => Complex.sin (k * σ u)) S := (hσ.const_mul _).csin
  exact ((hc.div_const _).mul (h1.sub h2)).add
    (((hσ.mul ((((h1.pow 2).sub (h2.pow 2)).add (h3.pow 2)).sub (h4.pow 2))).add
      (((h3.sub h4).mul hs).div_const _)).const_mul e)

theorem PP_bound {k N Λ : ℝ} {e σ a1 a2 y1 y2 : ℂ} (he : ‖e‖ ≤ 1) (hσ : ‖σ‖ ≤ N) (hΛ : 0 ≤ Λ)
    (h1 : ‖a1‖ ≤ Λ) (h2 : ‖a2‖ ≤ Λ) (h3 : ‖y1‖ ≤ Λ) (h4 : ‖y2‖ ≤ Λ) :
    ‖PP k e σ a1 a2 y1 y2‖ ≤ 4 * Λ * Real.exp (|k| * N) + N * (4 * Λ ^ 2) := by
  have hN : 0 ≤ N := (norm_nonneg _).trans hσ
  have hk : ‖(k : ℂ) * σ‖ ≤ |k| * N := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hσ (abs_nonneg _)
  set X := Real.exp (|k| * N)
  have hX : 0 < X := Real.exp_pos _
  have c1 : ‖Complex.cos (k * σ)‖ ≤ X := (norm_cos_le_exp _).trans (Real.exp_le_exp.mpr hk)
  have c2 : ‖Complex.sin (k * σ)‖ ≤ X := (norm_sin_le_exp _).trans (Real.exp_le_exp.mpr hk)
  have hpi : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [Real.pi_gt_three]
  have hdiv : ∀ z : ℂ, ‖z / (2 * Real.pi)‖ ≤ ‖z‖ := fun z => by
    rw [norm_div]; exact div_le_self (norm_nonneg _) hpi
  have d1 : ‖a1 - a2‖ ≤ 2 * Λ := (norm_sub_le _ _).trans (by linarith)
  have d2 : ‖y1 - y2‖ ≤ 2 * Λ := (norm_sub_le _ _).trans (by linarith)
  have sq : ∀ w : ℂ, ‖w‖ ≤ Λ → ‖w ^ 2‖ ≤ Λ ^ 2 := fun w hw => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  have d3 : ‖a1 ^ 2 - a2 ^ 2 + y1 ^ 2 - y2 ^ 2‖ ≤ 4 * Λ ^ 2 := by
    have := norm_sub_le (a1 ^ 2 - a2 ^ 2 + y1 ^ 2) (y2 ^ 2)
    have := norm_add_le (a1 ^ 2 - a2 ^ 2) (y1 ^ 2)
    have := norm_sub_le (a1 ^ 2) (a2 ^ 2)
    linarith [sq a1 h1, sq a2 h2, sq y1 h3, sq y2 h4]
  have t1 : ‖Complex.cos (k * σ) / (2 * Real.pi) * (a1 - a2)‖ ≤ X * (2 * Λ) := by
    rw [norm_mul]; exact mul_le_mul ((hdiv _).trans c1) d1 (norm_nonneg _) hX.le
  have t2 : ‖σ * (a1 ^ 2 - a2 ^ 2 + y1 ^ 2 - y2 ^ 2)‖ ≤ N * (4 * Λ ^ 2) := by
    rw [norm_mul]; exact mul_le_mul hσ d3 (norm_nonneg _) hN
  have t3 : ‖(y1 - y2) * Complex.sin (k * σ) / (2 * Real.pi)‖ ≤ 2 * Λ * X := by
    refine (hdiv _).trans ?_
    rw [norm_mul]; exact mul_le_mul d2 c2 (norm_nonneg _) (by linarith)
  unfold PP
  refine (norm_add_le _ _).trans ?_
  have t4 : ‖e * (σ * (a1 ^ 2 - a2 ^ 2 + y1 ^ 2 - y2 ^ 2) +
      (y1 - y2) * Complex.sin (k * σ) / (2 * Real.pi))‖ ≤ N * (4 * Λ ^ 2) + 2 * Λ * X := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) he).trans ((norm_add_le _ _).trans (add_le_add t2 t3))
  linarith

theorem nbhd_sub {a ρ : ℝ} (hρ : 5 * a ≤ ρ) : nbhd (-4 * a) (4 * a) a ⊆ ball (0 : ℂ) ρ := by
  rintro z ⟨x, hx, hd⟩
  rw [dist_eq_norm] at hd
  rw [mem_ball_zero_iff]
  have h1 : ‖z‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := by simpa using norm_add_le (z - (x : ℂ)) (x : ℂ)
  have h2 : ‖(x : ℂ)‖ ≤ 4 * a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hx.1], hx.2⟩
  linarith

/-- **Step 2 along a line**. -/
theorem phase_line {k ρ a m B Λ c0 K : ℝ} (ha : 0 < a) (hρ : 5 * a ≤ ρ) (hm : 0 < m)
    (hB : 0 < B) (hΛ : 0 < Λ) (hc0 : 0 < c0) (hK : 0 ≤ K) :
    ∃ C β : ℝ, 0 < β ∧ ∀ (σ a1 a2 y1 y2 : ℂ → ℂ) (t A1 A2 Y1 Y2 : ℝ → ℝ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      DifferentiableOn ℂ σ (ball 0 ρ) → DifferentiableOn ℂ a1 (ball 0 ρ) →
      DifferentiableOn ℂ a2 (ball 0 ρ) → DifferentiableOn ℂ y1 (ball 0 ρ) →
      DifferentiableOn ℂ y2 (ball 0 ρ) →
      (∀ u ∈ ball (0 : ℂ) ρ, ‖σ u‖ ≤ B * ‖u‖ ∧ ‖a1 u‖ ≤ Λ ∧ ‖a2 u‖ ≤ Λ ∧ ‖y1 u‖ ≤ Λ ∧ ‖y2 u‖ ≤ Λ) →
      (∀ u : ℝ, |u| < ρ → m ≤ t u ∧ σ u = ((u * t u : ℝ) : ℂ) ∧ a1 u = A1 u ∧ a2 u = A2 u ∧
        y1 u = Y1 u ∧ y2 u = Y2 u) →
      (∀ u : ℝ, 3 * a ≤ |u| → |u| ≤ 7 * a / 2 →
        |‖GG k (|u| * t u) (A1 u) (Y1 u)‖ ^ 2 - ‖GG k (|u| * t u) (A2 u) (Y2 u)‖ ^ 2| ≤ K * ε) →
      (∀ u ∈ Icc a (2 * a), 1 / 2 ≤ Real.cos (k * (u * t u)) ∧
        c0 ≤ (Real.sin (k * (u * t u)) / (4 * Real.pi * (u * t u)) + Y1 u) +
          (Real.sin (k * (u * t u)) / (4 * Real.pi * (u * t u)) + Y2 u)) →
      ∀ u ∈ Icc a (2 * a),
        ‖(((A1 u - A2 u : ℝ) : ℂ) + (Y1 u - Y2 u : ℝ) * Complex.I)‖ ≤ C * ε ^ β := by
  obtain ⟨C1, C2, β1, β2, hC1, hC2, hβ1, hβ1', hβ2, hβ2', hst⟩ := phase_step2 ha ha
  set N := B * ρ
  set M₀ := 4 * Λ * Real.exp (|k| * N) + N * (4 * Λ ^ 2)
  have hρ0 : 0 < ρ := by linarith
  have hN : 0 < N := by positivity
  have hM₀ : 0 < M₀ := by positivity
  set K' := N * K
  have hK' : 0 ≤ K' := by positivity
  set D1 := C1 * M₀ ^ (1 - β1) * K' ^ β1
  set D2 := C2 * M₀ ^ (1 - β2) * K' ^ β2
  set Z := 2 * Real.pi + (1 / (2 * (a * m)) + 2 * Λ * (2 * Real.pi)) / c0
  have hZ : 0 ≤ Z := by have := Real.pi_pos; positivity
  have hD1 : 0 ≤ D1 := by positivity
  have hD2 : 0 ≤ D2 := by positivity
  refine ⟨Z * (D1 + D2), min β1 β2, lt_min hβ1 hβ2, ?_⟩
  intro σ a1 a2 y1 y2 t A1 A2 Y1 Y2 ε hε0 hε1 hσ h1 h2 h3 h4 hb hr hH hpos u hu
  have hsub := nbhd_sub (a := a) hρ
  have hbd : ∀ e : ℂ, ‖e‖ ≤ 1 → ∀ z ∈ ball (0 : ℂ) ρ,
      ‖PP k e (σ z) (a1 z) (a2 z) (y1 z) (y2 z)‖ ≤ M₀ := by
    intro e he z hz
    obtain ⟨b0, b1, b2, b3, b4⟩ := hb z hz
    exact PP_bound he (b0.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le hB.le)) hΛ.le b1 b2 b3 b4
  have hrN : ∀ v : ℝ, |v| < ρ → |v| * t v ≤ N := by
    intro v hv
    have hv' : (v : ℂ) ∈ ball (0 : ℂ) ρ := by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    have h5 := (hb v hv').1
    obtain ⟨ht, hs, -⟩ := hr v hv
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (hm.trans_le ht), Complex.norm_real,
      Real.norm_eq_abs] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left hv.le hB.le)
  have hs := hst (fun z => PP k 1 (σ z) (a1 z) (a2 z) (y1 z) (y2 z))
    (fun z => PP k (-1) (σ z) (a1 z) (a2 z) (y1 z) (y2 z)) M₀ (K' * ε)
    ((PP_diff k 1 hσ h1 h2 h3 h4).mono hsub) ((PP_diff k (-1) hσ h1 h2 h3 h4).mono hsub)
    (fun z hz => ⟨hbd 1 (by simp) z (hsub hz), hbd (-1) (by simp) z (hsub hz)⟩)
    (fun v hv => ?_) (fun v hv => ?_) u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rotate_left
  · have hv0 : 0 < v := by linarith [hv.1]
    have hvρ : |v| < ρ := by rw [abs_of_pos hv0]; linarith [hv.2]
    obtain ⟨ht, e0, e1, e2, e3, e4⟩ := hr v hvρ
    have hrp : 0 < v * t v := mul_pos hv0 (hm.trans_le ht)
    show ‖PP k 1 (σ v) (a1 v) (a2 v) (y1 v) (y2 v)‖ ≤ _
    rw [e0, e1, e2, e3, e4, (GG_H k hrp _ _ _ _).1, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hrp]
    have h6 := hH v (by rw [abs_of_pos hv0]; exact hv.1) (by rw [abs_of_pos hv0]; exact hv.2)
    have h7 := hrN v hvρ
    rw [abs_of_pos hv0] at h6 h7
    calc _ ≤ N * (K * ε) := mul_le_mul h7 h6 (abs_nonneg _) hN.le
      _ = K' * ε := by simp only [K']; ring
  · have hv0 : v < 0 := by linarith [hv.2]
    have hvρ : |v| < ρ := by rw [abs_of_neg hv0]; linarith [hv.1]
    obtain ⟨ht, e0, e1, e2, e3, e4⟩ := hr v hvρ
    have hrp : 0 < |v| * t v := mul_pos (abs_pos.mpr hv0.ne) (hm.trans_le ht)
    have e5 : v * t v = -(|v| * t v) := by rw [abs_of_neg hv0]; ring
    show ‖PP k (-1) (σ v) (a1 v) (a2 v) (y1 v) (y2 v)‖ ≤ _
    rw [e0, e1, e2, e3, e4, e5, (GG_H k hrp _ _ _ _).2, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hrp]
    have h6 := hH v (by rw [abs_of_neg hv0]; linarith [hv.2]) (by rw [abs_of_neg hv0]; linarith [hv.1])
    calc _ ≤ N * (K * ε) := mul_le_mul (hrN v hvρ) h6 (abs_nonneg _) hN.le
      _ = K' * ε := by simp only [K']; ring
  -- separation
  have hu0 : 0 < u := ha.trans_le hu.1
  have huρ : |u| < ρ := by rw [abs_of_pos hu0]; linarith [hu.2]
  obtain ⟨ht, e0, e1, e2, e3, e4⟩ := hr u huρ
  have hrp : 0 < u * t u := mul_pos hu0 (hm.trans_le ht)
  obtain ⟨hcos, hbp⟩ := hpos u hu
  have hsum : ‖PP k 1 (σ u) (a1 u) (a2 u) (y1 u) (y2 u)‖ + ‖PP k (-1) (σ u) (a1 u) (a2 u) (y1 u) (y2 u)‖ ≤
      (D1 + D2) * ε ^ min β1 β2 := by
    refine hs.trans ?_
    have f1 : ∀ {Ci βi : ℝ}, 0 < Ci → 0 < βi → min β1 β2 ≤ βi →
        Ci * M₀ ^ (1 - βi) * (K' * ε) ^ βi ≤ Ci * M₀ ^ (1 - βi) * K' ^ βi * ε ^ min β1 β2 := by
      intro Ci βi hCi hβi hle
      rw [Real.mul_rpow hK' hε0, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (lt_min hβ1 hβ2).le hle) (by positivity)
    rw [add_mul]
    exact add_le_add (f1 hC1 hβ1 (min_le_left _ _)) (f1 hC2 hβ2 (min_le_right _ _))
  have p1 := PP_real k 1 hrp (u * t u) (Or.inl rfl) (A1 u) (A2 u) (Y1 u) (Y2 u)
  have p2 := PP_real k (-1) hrp (u * t u) (Or.inl rfl) (A1 u) (A2 u) (Y1 u) (Y2 u)
  rw [Complex.ofReal_one] at p1
  rw [Complex.ofReal_neg, Complex.ofReal_one] at p2
  rw [e0, e1, e2, e3, e4, p1, p2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at hsum
  have hA : |A1 u + A2 u| ≤ 2 * Λ := by
    have hu' : (u : ℂ) ∈ ball (0 : ℂ) ρ := by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨-, b1, b2, -, -⟩ := hb u hu'
    rw [e1, Complex.norm_real, Real.norm_eq_abs] at b1
    rw [e2, Complex.norm_real, Real.norm_eq_abs] at b2
    exact (abs_add_le _ _).trans (by linarith)
  have hsep := separation (cv := Real.cos (k * (u * t u))) (σ := u * t u) (s0 := a * m) (c0 := c0)
    (Ca := 2 * Λ) (ε := (D1 + D2) * ε ^ min β1 β2) (a1 := A1 u) (a2 := A2 u)
    (b1 := Real.sin (k * (u * t u)) / (4 * Real.pi * (u * t u)) + Y1 u)
    (b2 := Real.sin (k * (u * t u)) / (4 * Real.pi * (u * t u)) + Y2 u) hcos (by positivity)
    (mul_le_mul hu.1 ht hm.le hu0.le) hc0 hbp hA (by
      refine le_trans (le_of_eq ?_) hsum
      congr 2 <;> ring)
  have e6 : (Real.sin (k * (u * t u)) / (4 * Real.pi * (u * t u)) + Y1 u) -
      (Real.sin (k * (u * t u)) / (4 * Real.pi * (u * t u)) + Y2 u) = Y1 u - Y2 u := by ring
  rw [e6] at hsep
  refine hsep.trans (le_of_eq ?_)
  simp only [Z]; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.phase_line
