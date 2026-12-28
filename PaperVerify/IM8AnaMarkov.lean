import PaperVerify.IM8Net
import PaperVerify.IM8Prop

/-!
# The analytic core of lem:diff: derivative bounds for holomorphic functions on real intervals

Proof of lem:diff in the paper: the function is bounded by `exp(O(k₀ log n))` on a fixed complex
neighbourhood; truncating the Taylor series at degree `⌈n^{10}⌉` leaves an error (including two
derivatives) of `O(e^{−cn^{10}})`, negligible compared with `M ≥ e^{−n^8}`; Markov's inequality is then
applied twice to the polynomial.

Here the one-dimensional version is proved (complex-valued functions, real intervals):
* `markov_complex`: for a polynomial with complex coefficients, `|P| ≤ K` on a real interval ⇒
  `|P'| ≤ K·4n²/(β−α)` (rotate, then take the real part);
* `analytic_markov`: if `f` is holomorphic with `|f| ≤ 1` on `|z − c| ≤ R`, `|f| ≤ M` on `[c−r, c+r]`, and
  `4r ≤ R`, then for every `N`, `|f'| ≤ (M + 2·2^{−N})·2N²/r + 2·2^{−N}/r` on `[c−r, c+r]`.
Taking `N ≍ n^{10}` and `M ≥ e^{−n^8}` gives the bound `poly · M` of the paper (the bound `B` is
normalized to 1 by scaling).
For the second derivative apply the result once more to `f'` (bounded on radius `R/2` by the Cauchy estimate).
-/

open Polynomial Metric Finset Complex

namespace PaperVerify.IM8

/-- Markov's inequality on a real interval for polynomials with complex coefficients. -/
theorem markov_complex {p : ℂ[X]} {n : ℕ} (hdeg : p.natDegree ≤ n) {K : ℝ} (hK : 0 < K)
    {α β : ℝ} (hαβ : α < β) (hb : ∀ t ∈ Set.Icc α β, ‖p.eval (t : ℂ)‖ ≤ K) {x : ℝ}
    (hx : x ∈ Set.Icc α β) :
    ‖p.derivative.eval (x : ℂ)‖ ≤ K * (4 * (n : ℝ) ^ 2 / (β - α)) := by
  set w := p.derivative.eval (x : ℂ) with hw
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero]
    have : 0 < β - α := by linarith
    positivity
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨u, hu1, huw⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (u * w).re = ‖w‖ := by
    refine ⟨(starRingEnd ℂ) w * ((‖w‖⁻¹ : ℝ) : ℂ), ?_, ?_⟩
    · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hwn), mul_inv_cancel₀ hwn.ne']
    · rw [mul_right_comm, Complex.conj_mul', Complex.re_mul_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re, pow_two, mul_assoc, mul_inv_cancel₀ hwn.ne', mul_one]
  obtain ⟨R, hRd, hR⟩ := exists_re_poly p hdeg u
  have hRb : ∀ s ∈ Set.Icc α β, |R.eval s| ≤ K := by
    intro s hs
    rw [hR]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hu1, one_mul]; exact hb s hs
  have hderiv : R.derivative.eval x = (u * w).re := by
    have h1 : HasDerivAt (fun t : ℝ => R.eval t) (R.derivative.eval x) x := R.hasDerivAt x
    have h2 : HasDerivAt (fun t : ℝ => (u * p.eval (t : ℂ)).re) (u * w).re x :=
      ((p.hasDerivAt (x : ℂ)).const_mul u).real_of_complex
    have h3 : (fun t : ℝ => (u * p.eval (t : ℂ)).re) = fun t : ℝ => R.eval t := by
      funext t; rw [hR]
    rw [h3] at h2
    exact h1.unique h2
  have hm := markov_interval hRd hK hαβ hRb hx
  rw [hderiv, huw, abs_of_pos hwn] at hm
  exact hm

/-- **The analytic core of lem:diff** (first derivative). -/
theorem analytic_markov {f : ℂ → ℂ} {c R r M : ℝ} (hr : 0 < r) (hrR : 4 * r ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall (c : ℂ) R))
    (hB : ∀ z ∈ closedBall (c : ℂ) R, ‖f z‖ ≤ 1)
    (hM : ∀ t : ℝ, |t - c| ≤ r → ‖f t‖ ≤ M) (N : ℕ) {x : ℝ} (hx : |x - c| ≤ r) :
    ‖deriv f x‖ ≤ (M + 2 * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) +
      2 * (1 / 2 : ℝ) ^ N / r := by
  have hR : 0 < R := by linarith
  -- Taylor coefficients
  obtain ⟨Rn, hRn⟩ : ∃ Rn : NNReal, (Rn : ℝ) = R := ⟨⟨R, hR.le⟩, rfl⟩
  have hRn0 : 0 < Rn := by rw [← NNReal.coe_pos, hRn]; exact hR
  have hp : HasFPowerSeriesOnBall f (cauchyPowerSeries f (c : ℂ) R) (c : ℂ) (Rn : ENNReal) := by
    have hf' : DifferentiableOn ℂ f (closedBall (c : ℂ) (Rn : ℝ)) := by rw [hRn]; exact hf
    have := DifferentiableOn.hasFPowerSeriesOnBall (R := Rn) hf' hRn0
    rwa [hRn] at this
  set a : ℕ → ℂ := fun n => (cauchyPowerSeries f (c : ℂ) R).coeff n with ha
  have hcoef : ∀ n, ‖a n‖ ≤ R⁻¹ ^ n := by
    intro n
    simp only [ha]
    rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
    refine (norm_cauchyPowerSeries_le f c R n).trans ?_
    rw [abs_of_pos hR]
    have hI : (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c R θ)‖) ≤ 2 * Real.pi := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
        (C := 1) (f := fun θ => ‖f (circleMap c R θ)‖) (fun θ _ => by
          rw [norm_norm]; exact hB _ (circleMap_mem_closedBall c hR.le θ))
      rw [sub_zero, abs_of_pos Real.two_pi_pos, one_mul, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hq : 0 ≤ R⁻¹ ^ n := by positivity
    calc (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c R θ)‖) * R⁻¹ ^ n
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi) * R⁻¹ ^ n := by gcongr
      _ = R⁻¹ ^ n := by rw [inv_mul_cancel₀ hpi.ne', one_mul]
  -- the truncated polynomial
  set S : ℂ → ℂ := fun z => ∑ n ∈ range N, (z - c) ^ n * a n with hS
  have htail : ∀ z : ℂ, ‖z - c‖ ≤ R / 2 → ‖f z - S z‖ ≤ 2 * (1 / 2 : ℝ) ^ N := by
    intro z hz
    have hmem' : (z - c) ∈ Metric.eball (0 : ℂ) (Rn : ENNReal) := by
      rw [Metric.eball_coe, mem_ball_zero_iff, hRn]; linarith
    have hsum : HasSum (fun n => (z - c) ^ n * a n) (f z) := by
      have := hp.hasSum hmem'
      simp only [ha]
      simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff, add_sub_cancel] using this
    have h := tail_bound hsum (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (fun n => by
      rw [norm_mul, norm_pow]
      calc ‖z - c‖ ^ n * ‖a n‖ ≤ (R / 2) ^ n * R⁻¹ ^ n :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n) (hcoef n) (norm_nonneg _)
              (by positivity)
        _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; congr 1; field_simp) N
    rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h
    simp only [hS]
    linarith
  -- the truncated polynomial as a Polynomial
  set P : ℂ[X] := ∑ n ∈ range N, C (a n) * (X - C (c : ℂ)) ^ n with hP
  have hPeval : ∀ z, P.eval z = S z := by
    intro z
    simp only [hP, hS, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hPdeg : P.natDegree ≤ N := by
    refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_pow_le).trans ?_
    have h1 : (X - C (c : ℂ)).natDegree ≤ 1 := natDegree_X_sub_C_le (c : ℂ)
    have h2 : n < N := Finset.mem_range.1 hn
    calc n * (X - C (c : ℂ)).natDegree ≤ n * 1 := Nat.mul_le_mul_left n h1
      _ ≤ N := by omega
  -- Markov applied to the truncated polynomial
  have hSb : ∀ t ∈ Set.Icc (c - r) (c + r), ‖P.eval (t : ℂ)‖ ≤ M + 2 * (1 / 2 : ℝ) ^ N := by
    intro t ht
    have htc : |t - c| ≤ r := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hPeval]
    have h1 := hM t htc
    have h2 := htail (t : ℂ) (by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith)
    have h3 := norm_sub_norm_le (f (t : ℂ)) (S (t : ℂ))
    have h4 := norm_le_norm_add_norm_sub' (S (t : ℂ)) (f (t : ℂ))
    rw [norm_sub_rev] at h4
    linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (by simp [hr.le]))
  have hK : 0 < M + 2 * (1 / 2 : ℝ) ^ N := by positivity
  have hxI : x ∈ Set.Icc (c - r) (c + r) := ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
  have hmark := markov_complex hPdeg hK (by linarith : c - r < c + r) hSb hxI
  rw [show c + r - (c - r) = 2 * r by ring] at hmark
  -- Cauchy estimate for the remainder
  set g : ℂ → ℂ := fun z => f z - S z with hg
  have hSd : Differentiable ℂ S := by simp only [hS]; fun_prop
  have hball : closedBall (x : ℂ) r ⊆ closedBall (c : ℂ) R := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    have := dist_triangle z (x : ℂ) (c : ℂ)
    rw [Complex.dist_eq (x : ℂ), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hgd : DiffContOnCl ℂ g (ball (x : ℂ) r) := by
    have : DifferentiableOn ℂ g (closedBall (x : ℂ) r) :=
      (hf.mono hball).sub hSd.differentiableOn
    exact this.diffContOnCl_ball le_rfl
  have hgc : ‖deriv g x‖ ≤ 2 * (1 / 2 : ℝ) ^ N / r := by
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hr hgd fun z hz => ?_
    refine htail z ?_
    rw [mem_sphere, Complex.dist_eq] at hz
    have := norm_sub_le_norm_sub_add_norm_sub z (x : ℂ) (c : ℂ)
    rw [hz, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  -- combine
  have hfx : DifferentiableAt ℂ f x :=
    hf.differentiableAt (closedBall_mem_nhds_of_mem (by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith))
  have hdec : deriv f x = deriv S x + deriv g x := by
    have hgx : DifferentiableAt ℂ g x := hfx.sub (hSd x)
    have : f = fun z => S z + g z := by funext z; simp [hg]
    rw [this]
    exact ((hSd x).hasDerivAt.add hgx.hasDerivAt).deriv
  have hSder : deriv S x = P.derivative.eval (x : ℂ) := by
    have : S = fun z => P.eval z := by funext z; rw [hPeval]
    rw [this, Polynomial.deriv]
  rw [hdec, hSder]
  calc ‖P.derivative.eval (x : ℂ) + deriv g x‖ ≤ ‖P.derivative.eval (x : ℂ)‖ + ‖deriv g x‖ :=
        norm_add_le _ _
    _ ≤ (M + 2 * (1 / 2 : ℝ) ^ N) * (4 * (N : ℝ) ^ 2 / (2 * r)) + 2 * (1 / 2 : ℝ) ^ N / r :=
        add_le_add hmark hgc
    _ = (M + 2 * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) + 2 * (1 / 2 : ℝ) ^ N / r := by
        congr 2; field_simp; ring

/-- **The analytic core of lem:diff** (second derivative): apply `analytic_markov` once more to `(R/2)·f'`. -/
theorem analytic_markov_two {f : ℂ → ℂ} {c R r M : ℝ} (hr : 0 < r) (hrR : 8 * r ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall (c : ℂ) R))
    (hB : ∀ z ∈ closedBall (c : ℂ) R, ‖f z‖ ≤ 1)
    (hM : ∀ t : ℝ, |t - c| ≤ r → ‖f t‖ ≤ M) (N : ℕ) {x : ℝ} (hx : |x - c| ≤ r) :
    ‖deriv (deriv f) x‖ ≤ 2 / R * (((R / 2) * ((M + 2 * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) +
      2 * (1 / 2 : ℝ) ^ N / r) + 2 * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) +
      2 * (1 / 2 : ℝ) ^ N / r) := by
  have hR : 0 < R := by linarith
  have hR2 : 0 < R / 2 := by linarith
  have hopen : DifferentiableOn ℂ f (ball (c : ℂ) R) := hf.mono ball_subset_closedBall
  have hd' : DifferentiableOn ℂ (deriv f) (ball (c : ℂ) R) := hopen.deriv isOpen_ball
  have hsub : closedBall (c : ℂ) (R / 2) ⊆ ball (c : ℂ) R := closedBall_subset_ball (by linarith)
  set h : ℂ → ℂ := fun z => ((R / 2 : ℝ) : ℂ) * deriv f z with hh
  have hhd : DifferentiableOn ℂ h (closedBall (c : ℂ) (R / 2)) :=
    (hd'.mono hsub).const_mul _
  -- Cauchy: |f'| ≤ 2/R on |z − c| ≤ R/2
  have hcauchy : ∀ z ∈ closedBall (c : ℂ) (R / 2), ‖deriv f z‖ ≤ 1 / (R / 2) := by
    intro z hz
    have hzz : closedBall z (R / 2) ⊆ closedBall (c : ℂ) R := by
      intro w hw
      rw [mem_closedBall] at hw hz ⊢
      have := dist_triangle w z (c : ℂ)
      linarith
    have hdc : DiffContOnCl ℂ f (ball z (R / 2)) := (hf.mono hzz).diffContOnCl_ball le_rfl
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hR2 hdc fun w hw =>
      hB w (hzz (sphere_subset_closedBall hw))
  have hhB : ∀ z ∈ closedBall (c : ℂ) (R / 2), ‖h z‖ ≤ 1 := by
    intro z hz
    simp only [hh]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR2]
    have := hcauchy z hz
    calc R / 2 * ‖deriv f z‖ ≤ R / 2 * (1 / (R / 2)) := mul_le_mul_of_nonneg_left this hR2.le
      _ = 1 := by field_simp
  -- bound for the first derivative
  have hhM : ∀ t : ℝ, |t - c| ≤ r → ‖h t‖ ≤
      (R / 2) * ((M + 2 * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) + 2 * (1 / 2 : ℝ) ^ N / r) := by
    intro t ht
    simp only [hh]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR2]
    exact mul_le_mul_of_nonneg_left (analytic_markov hr (by linarith) hf hB hM N ht) hR2.le
  have h2 := analytic_markov (R := R / 2) hr (by linarith) hhd hhB hhM N hx
  -- deriv h = (R/2) f''
  have hxin : (x : ℂ) ∈ ball (c : ℂ) R := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hdx : DifferentiableAt ℂ (deriv f) x := hd'.differentiableAt (isOpen_ball.mem_nhds hxin)
  have hderiv : deriv h x = ((R / 2 : ℝ) : ℂ) * deriv (deriv f) x := deriv_const_mul _ hdx
  rw [hderiv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR2] at h2
  have e : ‖deriv (deriv f) x‖ = 2 / R * (R / 2 * ‖deriv (deriv f) x‖) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.markov_complex
#print axioms PaperVerify.IM8.analytic_markov
#print axioms PaperVerify.IM8.analytic_markov_two
