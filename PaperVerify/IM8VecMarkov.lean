import PaperVerify.IM8AnaMarkov

/-!
# lem:diff: version with values in a normed space (scalar duality for the Hilbert exterior power)

`F : ℂ → E` (a complex normed space, for example the Hilbert space of an exterior power). If `‖F‖ ≤ 1` on the disk
and `‖F‖ ≤ M` on the real interval, then `‖F′‖`, `‖F″‖` satisfy the same bounds as in the scalar case
(`analytic_markov`, `analytic_markov_two`).
Proof: by Hahn–Banach take a unit functional `φ` with `φ(F′(x)) = ‖F′(x)‖` and apply the scalar result to `φ ∘ F`.
-/

open Metric

namespace PaperVerify.IM8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem vec_markov {F : ℂ → E} {c R r M : ℝ} (hr : 0 < r) (hrR : 4 * r ≤ R)
    (hF : DifferentiableOn ℂ F (closedBall (c : ℂ) R))
    (hB : ∀ z ∈ closedBall (c : ℂ) R, ‖F z‖ ≤ 1)
    (hM : ∀ t : ℝ, |t - c| ≤ r → ‖F t‖ ≤ M) (N : ℕ) {x : ℝ} (hx : |x - c| ≤ r) :
    ‖deriv F x‖ ≤ (M + 2 * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) +
      2 * (1 / 2 : ℝ) ^ N / r := by
  have hxin : (x : ℂ) ∈ ball (c : ℂ) R := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hdiff : DifferentiableAt ℂ F x :=
    (hF.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hxin)
  by_cases h0 : deriv F x = 0
  · rw [h0, norm_zero]
    have : 0 ≤ M := (norm_nonneg _).trans (hM c (by simp [hr.le]))
    have := hr.le
    positivity
  obtain ⟨φ, hφ1, hφv⟩ := exists_dual_vector ℂ (deriv F x) (norm_ne_zero_iff.mpr h0)
  set f : ℂ → ℂ := fun z => φ (F z)
  have hφle : ∀ v, ‖φ v‖ ≤ ‖v‖ := fun v => by
    have := φ.le_opNorm v; rw [hφ1, one_mul] at this; exact this
  have hf : DifferentiableOn ℂ f (closedBall (c : ℂ) R) := φ.differentiable.comp_differentiableOn hF
  have hfB : ∀ z ∈ closedBall (c : ℂ) R, ‖f z‖ ≤ 1 := fun z hz => (hφle _).trans (hB z hz)
  have hfM : ∀ t : ℝ, |t - c| ≤ r → ‖f t‖ ≤ M := fun t ht => (hφle _).trans (hM t ht)
  have hd : deriv f x = φ (deriv F x) := by
    have := (φ.hasFDerivAt.comp_hasDerivAt (x : ℂ) hdiff.hasDerivAt)
    exact this.deriv
  have key := analytic_markov hr hrR hf hfB hfM N hx
  rw [hd, hφv] at key
  simpa using key

theorem vec_markov_two [CompleteSpace E] {F : ℂ → E} {c R r M : ℝ} (hr : 0 < r) (hrR : 8 * r ≤ R)
    (hF : DifferentiableOn ℂ F (closedBall (c : ℂ) R))
    (hB : ∀ z ∈ closedBall (c : ℂ) R, ‖F z‖ ≤ 1)
    (hM : ∀ t : ℝ, |t - c| ≤ r → ‖F t‖ ≤ M) (N : ℕ) {x : ℝ} (hx : |x - c| ≤ r) :
    ‖deriv (deriv F) x‖ ≤ 2 / R * (((R / 2) * ((M + 2 * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) +
      2 * (1 / 2 : ℝ) ^ N / r) + 2 * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) +
      2 * (1 / 2 : ℝ) ^ N / r) := by
  have hR : 0 < R := by linarith
  have hxin : (x : ℂ) ∈ ball (c : ℂ) R := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hopen : DifferentiableOn ℂ F (ball (c : ℂ) R) := hF.mono ball_subset_closedBall
  have hd' : DifferentiableOn ℂ (deriv F) (ball (c : ℂ) R) := hopen.deriv isOpen_ball
  have hdd : DifferentiableAt ℂ (deriv F) x := hd'.differentiableAt (isOpen_ball.mem_nhds hxin)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (by simp [hr.le]))
  by_cases h0 : deriv (deriv F) x = 0
  · rw [h0, norm_zero]
    have := hr.le
    positivity
  obtain ⟨φ, hφ1, hφv⟩ := exists_dual_vector ℂ (deriv (deriv F) x) (norm_ne_zero_iff.mpr h0)
  set f : ℂ → ℂ := fun z => φ (F z)
  have hφle : ∀ v, ‖φ v‖ ≤ ‖v‖ := fun v => by
    have := φ.le_opNorm v; rw [hφ1, one_mul] at this; exact this
  have hf : DifferentiableOn ℂ f (closedBall (c : ℂ) R) := φ.differentiable.comp_differentiableOn hF
  have hfB : ∀ z ∈ closedBall (c : ℂ) R, ‖f z‖ ≤ 1 := fun z hz => (hφle _).trans (hB z hz)
  have hfM : ∀ t : ℝ, |t - c| ≤ r → ‖f t‖ ≤ M := fun t ht => (hφle _).trans (hM t ht)
  have hev : deriv f =ᶠ[nhds (x : ℂ)] fun z => φ (deriv F z) := by
    filter_upwards [isOpen_ball.mem_nhds hxin] with z hz
    have hdz : DifferentiableAt ℂ F z := hopen.differentiableAt (isOpen_ball.mem_nhds hz)
    exact (φ.hasFDerivAt.comp_hasDerivAt z hdz.hasDerivAt).deriv
  have hd : deriv (deriv f) x = φ (deriv (deriv F) x) := by
    rw [hev.deriv_eq]
    exact (φ.hasFDerivAt.comp_hasDerivAt (x : ℂ) hdd.hasDerivAt).deriv
  have key := analytic_markov_two hr hrR hf hfB hfM N hx
  rw [hd, hφv] at key
  simpa using key

end PaperVerify.IM8

#print axioms PaperVerify.IM8.vec_markov
#print axioms PaperVerify.IM8.vec_markov_two
