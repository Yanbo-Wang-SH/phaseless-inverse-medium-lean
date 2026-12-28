import Mathlib

/-!
# lem:prop: analytic propagation on real intervals

Lemma `lem:prop`: `I ⊂ J` are real intervals, `f` is holomorphic on `J_ρ` and `|f| ≤ M₀`. Then
`sup_J |f| ≤ C M₀^{1−β} (sup_I |f|)^β`, where `C > 0` and `β ∈ (0,1)` depend only on `I, J, ρ`.

The proof follows the idea of the paper (small on an interval of length `2h` ⇒ small on the concentric interval
of length `4h`, then advance step by step along `J`), but the one-step estimate does not use Lagrange
interpolation at equally spaced nodes and the residue formula. It uses instead
Taylor polynomials (Cauchy estimates, `cauchyPowerSeries`) and the extremal property of Chebyshev polynomials
(Mathlib `Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one`).

* `poly_growth`: a real polynomial of degree ≤ n with `|P| ≤ K` on `[-1,1]` satisfies `|P| ≤ K·4ⁿ` on `[1,2]`;
* `one_step`: `‖f x‖ ≤ 2·4^m λ + 4·2^{-m}` (`|x − c| ≤ 2h`);
* `one_step'`: `‖f x‖ ≤ 12 λ^{1/3}`;
* `chain`: the step-by-step advance after normalization;
* `lem_prop`: the statement of the paper, with `C = 64`, `β = 3^{-(N+1)}`, `N = ⌈(B−A)/h⌉`,
  `h = min(ρ/9, (b−a)/2)`.
-/

open Polynomial Metric Finset
open scoped Real NNReal

namespace PaperVerify.IM8

/-! ### Bounds for Chebyshev polynomials on `[1,2]` -/

lemma cheb_bound {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) (n : ℕ) :
    0 ≤ (Chebyshev.T ℝ (n : ℤ)).eval t ∧
      (Chebyshev.T ℝ (n : ℤ)).eval t ≤ (Chebyshev.T ℝ ((n : ℤ) + 1)).eval t ∧
      (Chebyshev.T ℝ ((n : ℤ) + 1)).eval t ≤ 4 ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Chebyshev.T_zero, Chebyshev.T_one, eval_one, eval_X,
      pow_one]
    refine ⟨zero_le_one, h1, by linarith⟩
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    have e : (((n + 1 : ℕ) : ℤ) + 1) = (n : ℤ) + 2 := by push_cast; ring
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    have hrec : (Chebyshev.T ℝ ((n : ℤ) + 2)).eval t =
        2 * t * (Chebyshev.T ℝ ((n : ℤ) + 1)).eval t - (Chebyshev.T ℝ (n : ℤ)).eval t := by
      rw [Chebyshev.T_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [e, e1, hrec]
    refine ⟨a.trans b, by nlinarith, ?_⟩
    rw [pow_succ]; nlinarith

lemma cheb_le {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) (n : ℕ) :
    (Chebyshev.T ℝ (n : ℤ)).eval t ≤ 4 ^ n := by
  cases n with
  | zero => simp [Chebyshev.T_zero]
  | succ n =>
    have := (cheb_bound h1 h2 n).2.2
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e1]; exact this

lemma poly_growth (P : ℝ[X]) (n : ℕ) (hdeg : P.degree ≤ n) {K : ℝ} (hK : 0 < K)
    (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ K) {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) :
    |P.eval t| ≤ K * 4 ^ n := by
  have key : ∀ Q : ℝ[X], Q.degree ≤ n → (∀ x ∈ Set.Icc (-1 : ℝ) 1, |Q.eval x| ≤ 1) →
      Q.eval t ≤ 4 ^ n := by
    intro Q hQ hQb
    have := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) h1 hQ hQb
    simp only [Function.iterate_zero, id_eq] at this
    exact this.trans (cheb_le h1 h2 n)
  have hKi : 0 < K⁻¹ := inv_pos.2 hK
  have b1 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(K⁻¹ • P).eval x| ≤ 1 := by
    intro x hx
    rw [eval_smul, smul_eq_mul, abs_mul, abs_of_pos hKi]
    calc K⁻¹ * |P.eval x| ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left (hb x hx) hKi.le
      _ = 1 := inv_mul_cancel₀ hK.ne'
  have b2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |((-K⁻¹) • P).eval x| ≤ 1 := by
    intro x hx
    rw [eval_smul, smul_eq_mul, abs_mul, abs_neg, abs_of_pos hKi]
    calc K⁻¹ * |P.eval x| ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left (hb x hx) hKi.le
      _ = 1 := inv_mul_cancel₀ hK.ne'
  have u1 := key _ ((degree_smul_le _ _).trans hdeg) b1
  have u2 := key _ ((degree_smul_le _ _).trans hdeg) b2
  rw [eval_smul, smul_eq_mul] at u1 u2
  have v1 := mul_le_mul_of_nonneg_left u1 hK.le
  have v2 := mul_le_mul_of_nonneg_left u2 hK.le
  have e1 : K * (K⁻¹ * P.eval t) = P.eval t := by field_simp
  have e2 : K * (-K⁻¹ * P.eval t) = -P.eval t := by field_simp
  rw [e1] at v1; rw [e2] at v2
  rw [abs_le]; constructor <;> linarith

/-- Growth on the real axis of a "polynomial" with complex coefficients. -/
lemma real_growth (a : ℕ → ℂ) (m : ℕ) (w : ℝ) {K : ℝ} (hK : 0 < K)
    (hb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖∑ n ∈ range m, ((w * t : ℝ) : ℂ) ^ n * a n‖ ≤ K)
    {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) :
    ‖∑ n ∈ range m, ((w * t : ℝ) : ℂ) ^ n * a n‖ ≤ 2 * K * 4 ^ m := by
  have main : ∀ u : ℂ, ‖u‖ = 1 → ∀ t : ℝ, 1 ≤ t → t ≤ 2 →
      |(u * ∑ n ∈ range m, ((w * t : ℝ) : ℂ) ^ n * a n).re| ≤ K * 4 ^ m := by
    intro u hu t h1 h2
    have heval : ∀ s : ℝ, (∑ n ∈ range m, C ((u * a n).re * w ^ n) * X ^ n : ℝ[X]).eval s =
        (u * ∑ n ∈ range m, ((w * s : ℝ) : ℂ) ^ n * a n).re := by
      intro s
      rw [Finset.mul_sum, Complex.re_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow,
        show u * ((((w * s) ^ n : ℝ) : ℂ) * a n) = (u * a n) * (((w * s) ^ n : ℝ) : ℂ) by ring,
        Complex.re_mul_ofReal, mul_pow]
      ring
    have hdeg : (∑ n ∈ range m, C ((u * a n).re * w ^ n) * X ^ n : ℝ[X]).degree ≤ m :=
      (degree_sum_le _ _).trans (Finset.sup_le fun n hn =>
        (degree_C_mul_X_pow_le n _).trans (by exact_mod_cast (Finset.mem_range.1 hn).le))
    have hbd : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        |(∑ n ∈ range m, C ((u * a n).re * w ^ n) * X ^ n : ℝ[X]).eval s| ≤ K := by
      intro s hs
      rw [heval]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, hu, one_mul]; exact hb s hs
    have := poly_growth _ m hdeg hK hbd h1 h2
    rwa [heval] at this
  have r1 := main 1 (by simp) t h1 h2
  have r2 := main (-Complex.I) (by simp) t h1 h2
  rw [one_mul] at r1
  have e : (-Complex.I * ∑ n ∈ range m, ((w * t : ℝ) : ℂ) ^ n * a n).re =
      (∑ n ∈ range m, ((w * t : ℝ) : ℂ) ^ n * a n).im := by simp
  rw [e] at r2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  linarith

lemma tail_bound {F : ℂ} {g : ℕ → ℂ} (hs : HasSum g F) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hg : ∀ n, ‖g n‖ ≤ q ^ n) (m : ℕ) : ‖F - ∑ n ∈ range m, g n‖ ≤ q ^ m * (1 - q)⁻¹ := by
  have ht := (hasSum_nat_add_iff' m).2 hs
  have hgeo := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (q ^ m)
  exact ht.norm_le_of_bounded hgeo fun n => by
    rw [← pow_add, add_comm]; exact hg _

/-! ### One-step estimate -/

lemma one_step {f : ℂ → ℂ} {c h : ℝ} (hh : 0 < h)
    (hf : DifferentiableOn ℂ f (closedBall (c : ℂ) (8 * h)))
    (hb : ∀ z ∈ closedBall (c : ℂ) (8 * h), ‖f z‖ ≤ 1) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl : ∀ x : ℝ, |x - c| ≤ h → ‖f x‖ ≤ lam) (m : ℕ) {x : ℝ} (hx : |x - c| ≤ 2 * h) :
    ‖f x‖ ≤ 2 * 4 ^ m * lam + 4 * (1 / 2) ^ m := by
  obtain ⟨R8, hR8⟩ : ∃ R8 : ℝ, R8 = 8 * h := ⟨_, rfl⟩
  rw [← hR8] at hf hb
  have hR : 0 < R8 := by rw [hR8]; positivity
  obtain ⟨Rn, hRn⟩ : ∃ Rn : NNReal, (Rn : ℝ) = R8 := ⟨⟨R8, hR.le⟩, rfl⟩
  have hRn0 : 0 < Rn := by rw [← NNReal.coe_pos, hRn]; exact hR
  have hp : HasFPowerSeriesOnBall f (cauchyPowerSeries f (c : ℂ) R8) (c : ℂ)
      (Rn : ENNReal) := by
    have hf' : DifferentiableOn ℂ f (closedBall (c : ℂ) (Rn : ℝ)) := by rw [hRn]; exact hf
    have := DifferentiableOn.hasFPowerSeriesOnBall (R := Rn) hf' hRn0
    rwa [hRn] at this
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ, a = fun n => (cauchyPowerSeries f (c : ℂ) R8).coeff n :=
    ⟨_, rfl⟩
  have hcoef : ∀ n, ‖a n‖ ≤ R8⁻¹ ^ n := by
    intro n
    rw [ha]
    show ‖(cauchyPowerSeries f (c : ℂ) R8).coeff n‖ ≤ _
    rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
    refine (norm_cauchyPowerSeries_le f c R8 n).trans ?_
    rw [abs_of_pos hR]
    have hI : (∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap c R8 θ)‖) ≤ 2 * π := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := 1)
        (f := fun θ => ‖f (circleMap c R8 θ)‖) (fun θ _ => by
          rw [norm_norm]; exact hb _ (circleMap_mem_closedBall c hR.le θ))
      rw [sub_zero, abs_of_pos Real.two_pi_pos, one_mul, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have hpi : 0 < 2 * π := Real.two_pi_pos
    have hq : 0 ≤ R8⁻¹ ^ n := by positivity
    calc (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap c R8 θ)‖) * R8⁻¹ ^ n
        ≤ (2 * π)⁻¹ * (2 * π) * R8⁻¹ ^ n := by gcongr
      _ = R8⁻¹ ^ n := by rw [inv_mul_cancel₀ hpi.ne', one_mul]
  have hsum : ∀ y : ℝ, |y| < R8 →
      HasSum (fun n => ((y : ℝ) : ℂ) ^ n * a n) (f ((c : ℂ) + (y : ℂ))) := by
    intro y hy
    have hmem : (y : ℂ) ∈ Metric.eball (0 : ℂ) (Rn : ENNReal) := by
      rw [Metric.eball_coe, mem_ball_zero_iff, Complex.norm_real, hRn]
      exact hy
    have := hp.hasSum hmem
    rw [ha]
    simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff] using this
  have htail : ∀ r q : ℝ, r * R8⁻¹ = q → q < 1 → ∀ y : ℝ, |y| ≤ r →
      ‖f ((c : ℂ) + (y : ℂ)) - ∑ n ∈ range m, ((y : ℝ) : ℂ) ^ n * a n‖ ≤ q ^ m * (1 - q)⁻¹ := by
    intro r q hrq hq1 y hy
    have hr0 : 0 ≤ r := (abs_nonneg y).trans hy
    have hq0 : 0 ≤ q := by rw [← hrq]; positivity
    have hrR : r < R8 := by
      have : r = q * R8 := by rw [← hrq]; field_simp
      rw [this]; nlinarith
    refine tail_bound (hsum y (lt_of_le_of_lt hy hrR)) hq0 hq1 (fun n => ?_) m
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← hrq, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy n) (hcoef n) (norm_nonneg _)
      (pow_nonneg hr0 n)
  have hxc : ((x : ℝ) : ℂ) = (c : ℂ) + ((x - c : ℝ) : ℂ) := by push_cast; ring
  by_cases hcase : |x - c| ≤ h
  · have h1 := hl x hcase
    have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have h2 : (0 : ℝ) ≤ 4 * (1 / 2) ^ m := by positivity
    nlinarith
  · rw [not_le] at hcase
    have hK : 0 < lam + (1 / 8) ^ m * (8 / 7 : ℝ) := by positivity
    have hq8 : h * R8⁻¹ = 1 / 8 := by rw [hR8]; field_simp
    have hq4 : 2 * h * R8⁻¹ = 1 / 4 := by rw [hR8]; field_simp; norm_num
    have hinner : ∀ w : ℝ, |w| = h → ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        ‖∑ n ∈ range m, ((w * t : ℝ) : ℂ) ^ n * a n‖ ≤ lam + (1 / 8) ^ m * (8 / 7 : ℝ) := by
      intro w hw t ht
      have hwt : |w * t| ≤ h := by
        rw [abs_mul, hw]
        have : |t| ≤ 1 := abs_le.2 ht
        nlinarith
      have ht1 := htail h (1 / 8) hq8 (by norm_num) (w * t) hwt
      have hfl := hl (c + w * t) (by rwa [add_sub_cancel_left])
      rw [show ((c + w * t : ℝ) : ℂ) = (c : ℂ) + ((w * t : ℝ) : ℂ) by push_cast; ring] at hfl
      have e78 : (1 - 1 / 8 : ℝ)⁻¹ = 8 / 7 := by norm_num
      rw [e78] at ht1
      have := norm_sub_norm_le (∑ n ∈ range m, ((w * t : ℝ) : ℂ) ^ n * a n)
        (f ((c : ℂ) + ((w * t : ℝ) : ℂ)))
      rw [norm_sub_rev] at this
      linarith
    have houter : ‖∑ n ∈ range m, ((x - c : ℝ) : ℂ) ^ n * a n‖ ≤
        2 * (lam + (1 / 8) ^ m * (8 / 7 : ℝ)) * 4 ^ m := by
      by_cases hs : 0 ≤ x - c
      · rw [abs_of_nonneg hs] at hcase hx
        have h1 : 1 ≤ (x - c) / h := by rw [le_div_iff₀ hh]; linarith
        have h2 : (x - c) / h ≤ 2 := by rw [div_le_iff₀ hh]; linarith
        have := real_growth a m h hK (hinner h (abs_of_pos hh)) h1 h2
        rwa [show h * ((x - c) / h) = x - c by field_simp] at this
      · rw [not_le] at hs
        rw [abs_of_neg hs] at hcase hx
        have h1 : 1 ≤ -(x - c) / h := by rw [le_div_iff₀ hh]; linarith
        have h2 : -(x - c) / h ≤ 2 := by rw [div_le_iff₀ hh]; linarith
        have := real_growth a m (-h) hK (hinner (-h) (by rw [abs_neg, abs_of_pos hh])) h1 h2
        rwa [show -h * (-(x - c) / h) = x - c by field_simp] at this
    have ht2 := htail (2 * h) (1 / 4) hq4 (by norm_num) (x - c) hx
    have e34 : (1 - 1 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
    rw [e34, ← hxc] at ht2
    have hn := norm_sub_norm_le (f x) (∑ n ∈ range m, ((x - c : ℝ) : ℂ) ^ n * a n)
    have p84 : (1 / 8 : ℝ) ^ m * 4 ^ m = (1 / 2) ^ m := by rw [← mul_pow]; norm_num
    have p42 : (1 / 4 : ℝ) ^ m ≤ (1 / 2) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have p2 : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
    have ex : 2 * (lam + (1 / 8) ^ m * (8 / 7 : ℝ)) * 4 ^ m =
        2 * 4 ^ m * lam + 16 / 7 * ((1 / 8 : ℝ) ^ m * 4 ^ m) := by ring
    rw [ex, p84] at houter
    linarith

lemma one_step' {f : ℂ → ℂ} {c h : ℝ} (hh : 0 < h)
    (hf : DifferentiableOn ℂ f (closedBall (c : ℂ) (8 * h)))
    (hb : ∀ z ∈ closedBall (c : ℂ) (8 * h), ‖f z‖ ≤ 1) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl : ∀ x : ℝ, |x - c| ≤ h → ‖f x‖ ≤ lam) {x : ℝ} (hx : |x - c| ≤ 2 * h) :
    ‖f x‖ ≤ 12 * lam ^ ((3 : ℝ)⁻¹) := by
  have hstep := fun m => one_step hh hf hb hl0 hl m hx
  rcases hl0.eq_or_lt with h0 | hpos
  · subst h0
    rw [Real.zero_rpow (by norm_num), mul_zero]
    by_contra hc
    rw [not_le] at hc
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ‖f x‖ / 4 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have := hstep m
    linarith
  · by_cases h1 : 1 ≤ lam
    · have hxm : ((x : ℝ) : ℂ) ∈ closedBall (c : ℂ) (8 * h) := by
        rw [mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        linarith
      have := hb _ hxm
      have := Real.one_le_rpow h1 (show (0 : ℝ) ≤ (3 : ℝ)⁻¹ by norm_num)
      linarith
    · rw [not_le] at h1
      obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (x := 1 / lam) (y := (8 : ℝ))
        (by rw [le_div_iff₀ hpos]; linarith) (by norm_num)
      have hμ : 0 < lam ^ ((3 : ℝ)⁻¹) := Real.rpow_pos_of_pos hpos _
      have hμ3 : (lam ^ ((3 : ℝ)⁻¹)) ^ 3 = lam := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
      have hE : (0 : ℝ) < 8 ^ m := by positivity
      have k1 : (8 : ℝ) ^ m * lam ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hm1 hpos.le
        rwa [one_div, inv_mul_cancel₀ hpos.ne'] at this
      have k2 : 1 < (8 : ℝ) ^ (m + 1) * lam := by
        have := mul_lt_mul_of_pos_right hm2 hpos
        rwa [one_div, inv_mul_cancel₀ hpos.ne'] at this
      have p0 : (0 : ℝ) < (1 / 2) ^ m := by positivity
      have e48 : (4 : ℝ) ^ m = (1 / 2) ^ m * 8 ^ m := by rw [← mul_pow]; norm_num
      have a1 : (4 : ℝ) ^ m * lam ≤ (1 / 2) ^ m := by
        rw [e48, mul_assoc]; nlinarith
      have a2 : (1 / 2 : ℝ) ^ m < 2 * lam ^ ((3 : ℝ)⁻¹) := by
        refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
        rw [mul_pow, hμ3, ← pow_mul, mul_comm m 3, pow_mul]
        have e8 : ((1 / 2 : ℝ) ^ 3) ^ m * 8 ^ m = 1 := by rw [← mul_pow]; norm_num
        rw [pow_succ] at k2
        nlinarith
      have := hstep m
      nlinarith

/-! ### Advancing along the interval -/

/-- `J_ρ`: the complex numbers at distance less than `ρ` from the real interval `[A,B]`. -/
def nbhd (A B ρ : ℝ) : Set ℂ := {z | ∃ x ∈ Set.Icc A B, dist z (x : ℂ) < ρ}

lemma closedBall_subset_nbhd {A B ρ c r : ℝ} (hc : c ∈ Set.Icc A B) (hr : r < ρ) :
    closedBall (c : ℂ) r ⊆ nbhd A B ρ := fun z hz =>
  ⟨c, hc, lt_of_le_of_lt (mem_closedBall.1 hz) hr⟩

lemma chain {A B a b ρ h : ℝ} (hAa : A ≤ a) (hbB : b ≤ B) (hh : 0 < h) (hh9 : 9 * h ≤ ρ)
    (hh2 : 2 * h ≤ b - a) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (nbhd A B ρ))
    (hb1 : ∀ z ∈ nbhd A B ρ, ‖f z‖ ≤ 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hI : ∀ x ∈ Set.Icc a b, ‖f (x : ℂ)‖ ≤ ε) (k : ℕ) :
    ∀ x ∈ Set.Icc A B, a - k * h ≤ x → x ≤ b + k * h →
      ‖f (x : ℂ)‖ ≤ 64 * ε ^ (((3 : ℝ)⁻¹) ^ k) := by
  induction k with
  | zero =>
    intro x _ h1 h2
    simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero] at h1 h2
    have := hI x ⟨h1, h2⟩
    rw [pow_zero, Real.rpow_one]; linarith
  | succ k ih =>
    intro x hxJ h1 h2
    push_cast at h1 h2
    have hγk : (0 : ℝ) ≤ ((3 : ℝ)⁻¹) ^ k := by positivity
    have hlam0 : 0 ≤ 64 * ε ^ (((3 : ℝ)⁻¹) ^ k) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hε0 _)
    have hcube : (64 * ε ^ (((3 : ℝ)⁻¹) ^ k)) ^ ((3 : ℝ)⁻¹) =
        4 * ε ^ (((3 : ℝ)⁻¹) ^ (k + 1)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hε0 _), ← Real.rpow_mul hε0,
        ← pow_succ]
      congr 1
      have : (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [this]
      have := Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 4 by norm_num) (show (3 : ℕ) ≠ 0 by norm_num)
      simpa using this
    have hkh : (0 : ℝ) ≤ k * h := by positivity
    have step : ∀ c : ℝ, c ∈ Set.Icc A B →
        (∀ y : ℝ, |y - c| ≤ h → y ∈ Set.Icc A B ∧ a - k * h ≤ y ∧ y ≤ b + k * h) →
        |x - c| ≤ 2 * h → ‖f (x : ℂ)‖ ≤ 64 * ε ^ (((3 : ℝ)⁻¹) ^ (k + 1)) := by
      intro c hc hys hxc
      have hsub : closedBall (c : ℂ) (8 * h) ⊆ nbhd A B ρ :=
        closedBall_subset_nbhd hc (by linarith)
      have := one_step' hh (hf.mono hsub) (fun z hz => hb1 z (hsub hz)) hlam0
        (fun y hy => ih y (hys y hy).1 (hys y hy).2.1 (hys y hy).2.2) hxc
      rw [hcube] at this
      have hnn : 0 ≤ ε ^ (((3 : ℝ)⁻¹) ^ (k + 1)) := Real.rpow_nonneg hε0 _
      linarith
    by_cases hin : a - k * h ≤ x ∧ x ≤ b + k * h
    · have := ih x hxJ hin.1 hin.2
      have hmono : ε ^ (((3 : ℝ)⁻¹) ^ k) ≤ ε ^ (((3 : ℝ)⁻¹) ^ (k + 1)) :=
        Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (by positivity)
          (by rw [pow_succ]; nlinarith)
      linarith
    · by_cases hright : b + k * h < x
      · refine step (b + k * h - h) ⟨by linarith, by linarith [hxJ.2]⟩ (fun y hy => ?_) ?_
        · rw [abs_le] at hy
          exact ⟨⟨by linarith, by linarith [hxJ.2]⟩, by linarith, by linarith⟩
        · rw [abs_le]; constructor <;> linarith
      · have hleft : x < a - k * h := by
          by_contra hc
          exact hin ⟨not_lt.1 hc, not_lt.1 hright⟩
        refine step (a - k * h + h) ⟨by linarith [hxJ.1], by linarith⟩ (fun y hy => ?_) ?_
        · rw [abs_le] at hy
          exact ⟨⟨by linarith [hxJ.1], by linarith⟩, by linarith, by linarith⟩
        · rw [abs_le]; constructor <;> linarith

/-- **Lemma lem:prop**. `I = [a,b] ⊂ J = [A,B]`, `a < b`; `J_ρ = nbhd A B ρ`.
`ε` is any upper bound for `|f|` on `I` (`ε = sup_I |f|` gives the statement of the paper). -/
theorem lem_prop {A B a b ρ : ℝ} (hAa : A ≤ a) (hab : a < b) (hbB : b ≤ B) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (f : ℂ → ℂ) (M₀ ε : ℝ), DifferentiableOn ℂ f (nbhd A B ρ) →
        (∀ z ∈ nbhd A B ρ, ‖f z‖ ≤ M₀) → (∀ x ∈ Set.Icc a b, ‖f (x : ℂ)‖ ≤ ε) →
        ∀ x ∈ Set.Icc A B, ‖f (x : ℂ)‖ ≤ C * M₀ ^ (1 - β) * ε ^ β := by
  obtain ⟨h, hh, hh9, hh2⟩ : ∃ h : ℝ, 0 < h ∧ 9 * h ≤ ρ ∧ 2 * h ≤ b - a := by
    refine ⟨min (ρ / 9) ((b - a) / 2), lt_min (by positivity) (by linarith), ?_, ?_⟩
    · have := min_le_left (ρ / 9) ((b - a) / 2); linarith
    · have := min_le_right (ρ / 9) ((b - a) / 2); linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((B - A) / h)
  have hNh : B - A ≤ N * h := by rwa [div_le_iff₀ hh] at hN
  have hβ0 : (0 : ℝ) < ((3 : ℝ)⁻¹) ^ (N + 1) := by positivity
  have hβ1 : ((3 : ℝ)⁻¹) ^ (N + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  refine ⟨64, by norm_num, ((3 : ℝ)⁻¹) ^ (N + 1), hβ0, hβ1, ?_⟩
  intro f M₀ ε hf hM hI x hx
  have hxn : ((x : ℝ) : ℂ) ∈ nbhd A B ρ := ⟨x, hx, by simpa using hρ⟩
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM _ hxn)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hI a ⟨le_rfl, hab.le⟩)
  rcases hM0.eq_or_lt with hz | hMpos
  · have h0 := hM _ hxn
    rw [← hz] at h0 ⊢
    refine h0.trans ?_
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _))
      (Real.rpow_nonneg hε0 _)
  · have hsplit : M₀ = M₀ ^ (1 - ((3 : ℝ)⁻¹) ^ (N + 1)) * M₀ ^ (((3 : ℝ)⁻¹) ^ (N + 1)) := by
      rw [← Real.rpow_add hMpos]; simp
    have hp1 : 0 < M₀ ^ (1 - ((3 : ℝ)⁻¹) ^ (N + 1)) := Real.rpow_pos_of_pos hMpos _
    by_cases hεM : ε ≤ M₀
    · have hg : DifferentiableOn ℂ (fun z => f z / (M₀ : ℂ)) (nbhd A B ρ) :=
        hf.div_const _
      have hgb : ∀ z ∈ nbhd A B ρ, ‖f z / (M₀ : ℂ)‖ ≤ 1 := by
        intro z hz
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos,
          div_le_one hMpos]
        exact hM z hz
      have hgI : ∀ y ∈ Set.Icc a b, ‖f (y : ℂ) / (M₀ : ℂ)‖ ≤ ε / M₀ := by
        intro y hy
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
        exact div_le_div_of_nonneg_right (hI y hy) hMpos.le
      have hc := chain hAa hbB hh hh9 hh2 hg hgb (div_nonneg hε0 hMpos.le)
        ((div_le_one hMpos).2 hεM) hgI (N + 1) x hx
        (by push_cast; nlinarith [hx.1]) (by push_cast; nlinarith [hx.2])
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos,
        div_le_iff₀ hMpos, Real.div_rpow hε0 hMpos.le] at hc
      have hp2 : 0 < M₀ ^ (((3 : ℝ)⁻¹) ^ (N + 1)) := Real.rpow_pos_of_pos hMpos _
      calc ‖f (x : ℂ)‖ ≤ 64 * (ε ^ (((3 : ℝ)⁻¹) ^ (N + 1)) /
            M₀ ^ (((3 : ℝ)⁻¹) ^ (N + 1))) * M₀ := hc
        _ = 64 * M₀ ^ (1 - ((3 : ℝ)⁻¹) ^ (N + 1)) * ε ^ (((3 : ℝ)⁻¹) ^ (N + 1)) := by
          have key : ∀ E Ma Mb Mz : ℝ, 0 < Mb → Mz = Ma * Mb →
              64 * (E / Mb) * Mz = 64 * Ma * E := by
            intro E Ma Mb Mz hb he; rw [he]; field_simp
          exact key _ _ _ _ hp2 hsplit
    · rw [not_le] at hεM
      have h1 := hM _ hxn
      have h2 : M₀ ^ (((3 : ℝ)⁻¹) ^ (N + 1)) ≤ ε ^ (((3 : ℝ)⁻¹) ^ (N + 1)) :=
        Real.rpow_le_rpow hMpos.le hεM.le hβ0.le
      have h3 : M₀ ≤ M₀ ^ (1 - ((3 : ℝ)⁻¹) ^ (N + 1)) * ε ^ (((3 : ℝ)⁻¹) ^ (N + 1)) := by
        calc M₀ = M₀ ^ (1 - ((3 : ℝ)⁻¹) ^ (N + 1)) * M₀ ^ (((3 : ℝ)⁻¹) ^ (N + 1)) := hsplit
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hp1.le
      have h4 : 0 ≤ M₀ ^ (1 - ((3 : ℝ)⁻¹) ^ (N + 1)) * ε ^ (((3 : ℝ)⁻¹) ^ (N + 1)) :=
        mul_nonneg hp1.le (Real.rpow_nonneg hε0 _)
      nlinarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.one_step'
#print axioms PaperVerify.IM8.lem_prop
