import PaperVerify.IM8Markov

/-!
# (eq:net), (eq:grid): sampling estimate on a square (abstract form)

The sampling estimate after lem:poles: on a square `Q` (side length `L`), let `P` be a polynomial of degree ≤ a
in each coordinate. If every point of `Q` is within δ, in both coordinates, of some net point in `Q`,
and `16 a² δ ≤ L`, then `sup_Q |P| ≤ 2 max_{net} |P|` (eq:net).
If `g` differs from such a polynomial by ≤ η on `Q`, then `sup_Q |g| ≤ 2 max_{net} |g| + 3η` (second half of
eq:grid).

This is only the part independent of the charts of the sphere. In the paper, the hypothesis `hcov` comes from the
uniform Lipschitz property of the chart and its inverse, the covering radius n^{-10} of the net, and first moving
inward at the corners; `η` comes from the two geometric tails of the Taylor polynomial.

* `lip_of_bound`: a polynomial with complex coefficients bounded on a real interval is Lipschitz there (Markov
  inequality and mean value theorem);
* `net_bound`: (eq:net);
* `grid_bound`: the second half of (eq:grid).
-/

open Polynomial Finset

namespace PaperVerify.IM8

/-- A real polynomial bounded by `K` on an interval ⇒ Lipschitz constant `K·4n²/(β−α)`. -/
lemma real_lip {R : ℝ[X]} {n : ℕ} (hdeg : R.natDegree ≤ n) {K : ℝ} (hK : 0 < K)
    {α β : ℝ} (hαβ : α < β) (hb : ∀ x ∈ Set.Icc α β, |R.eval x| ≤ K)
    {x x' : ℝ} (hx : x ∈ Set.Icc α β) (hx' : x' ∈ Set.Icc α β) :
    |R.eval x - R.eval x'| ≤ K * (4 * (n : ℝ) ^ 2 / (β - α)) * |x - x'| := by
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun s : ℝ => R.eval s) (s := Set.Icc α β) (C := K * (4 * (n : ℝ) ^ 2 / (β - α)))
    (fun s _ => R.differentiableAt)
    (fun s hs => by
      rw [Polynomial.deriv, Real.norm_eq_abs]
      exact markov_interval hdeg hK hαβ hb hs)
    (convex_Icc α β) hx' hx
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at hmv

/-- The "real part polynomial" of a polynomial with complex coefficients. -/
lemma exists_re_poly (p : ℂ[X]) {n : ℕ} (hdeg : p.natDegree ≤ n) (u : ℂ) :
    ∃ R : ℝ[X], R.natDegree ≤ n ∧ ∀ s : ℝ, R.eval s = (u * p.eval (s : ℂ)).re := by
  refine ⟨∑ k ∈ range (n + 1), C ((u * p.coeff k).re) * X ^ k, ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · intro s
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (s : ℂ), Finset.mul_sum, Complex.re_sum,
      eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow,
      show u * (p.coeff k * ((s ^ k : ℝ) : ℂ)) = (u * p.coeff k) * ((s ^ k : ℝ) : ℂ) by ring,
      Complex.re_mul_ofReal]

/-- A polynomial with complex coefficients restricted to a real interval: bounded by `K` ⇒ Lipschitz constant
`K·4n²/(β−α)`. -/
lemma lip_of_bound {p : ℂ[X]} {n : ℕ} (hdeg : p.natDegree ≤ n) {K : ℝ} (hK : 0 < K)
    {α β : ℝ} (hαβ : α < β) (hb : ∀ x ∈ Set.Icc α β, ‖p.eval (x : ℂ)‖ ≤ K)
    {x x' : ℝ} (hx : x ∈ Set.Icc α β) (hx' : x' ∈ Set.Icc α β) :
    ‖p.eval (x : ℂ) - p.eval (x' : ℂ)‖ ≤ K * (4 * (n : ℝ) ^ 2 / (β - α)) * |x - x'| := by
  have hq : 0 ≤ K * (4 * (n : ℝ) ^ 2 / (β - α)) := by
    have : 0 < β - α := by linarith
    positivity
  by_cases hw : p.eval (x : ℂ) - p.eval (x' : ℂ) = 0
  · rw [hw, norm_zero]; exact mul_nonneg hq (abs_nonneg _)
  obtain ⟨w, hwdef⟩ : ∃ w : ℂ, w = p.eval (x : ℂ) - p.eval (x' : ℂ) := ⟨_, rfl⟩
  rw [← hwdef] at hw ⊢
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨u, hu1, huw⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (u * w).re = ‖w‖ := by
    refine ⟨(starRingEnd ℂ) w * ((‖w‖⁻¹ : ℝ) : ℂ), ?_, ?_⟩
    · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hwn), mul_inv_cancel₀ hwn.ne']
    · rw [mul_right_comm, Complex.conj_mul', Complex.re_mul_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re, sq, mul_assoc, mul_inv_cancel₀ hwn.ne', mul_one]
  obtain ⟨R, hRd, hR⟩ := exists_re_poly p hdeg u
  have hRb : ∀ s ∈ Set.Icc α β, |R.eval s| ≤ K := by
    intro s hs
    rw [hR]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hu1, one_mul]; exact hb s hs
  have h := real_lip hRd hK hαβ hRb hx hx'
  rw [hR, hR, ← Complex.sub_re, ← mul_sub, ← hwdef, huw, abs_of_pos hwn] at h
  exact h

/-- Polynomials in two variables with complex coefficients and degree ≤ a in each coordinate (restricted to real
points). -/
def poly2 (a : ℕ) (c : ℕ → ℕ → ℂ) (z : ℝ × ℝ) : ℂ :=
  ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1), c i j * (z.1 : ℂ) ^ i * (z.2 : ℂ) ^ j

lemma continuous_poly2 (a : ℕ) (c : ℕ → ℕ → ℂ) : Continuous (poly2 a c) := by
  unfold poly2
  fun_prop

/-- The square `[x₀, x₀+L] × [y₀, y₀+L]`. -/
def sq (x₀ y₀ L : ℝ) : Set (ℝ × ℝ) := Set.Icc x₀ (x₀ + L) ×ˢ Set.Icc y₀ (y₀ + L)

/-- Lipschitz estimate with one coordinate fixed. -/
lemma poly2_lip (a : ℕ) (c : ℕ → ℕ → ℂ) {x₀ y₀ L S : ℝ} (hL : 0 < L) (hS : 0 < S)
    (hb : ∀ z ∈ sq x₀ y₀ L, ‖poly2 a c z‖ ≤ S) {z g : ℝ × ℝ} (hz : z ∈ sq x₀ y₀ L)
    (hg : g ∈ sq x₀ y₀ L) :
    ‖poly2 a c z - poly2 a c g‖ ≤ S * (4 * (a : ℝ) ^ 2 / L) * (|z.1 - g.1| + |z.2 - g.2|) := by
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hg1, hg2⟩ := hg
  -- first coordinate
  have e1 : ∀ s y : ℝ, poly2 a c (s, y) =
      (∑ i ∈ range (a + 1), C (∑ j ∈ range (a + 1), c i j * (y : ℂ) ^ j) * X ^ i : ℂ[X]).eval
        (s : ℂ) := by
    intro s y
    rw [eval_finsetSum]; unfold poly2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∀ x s : ℝ, poly2 a c (x, s) =
      (∑ j ∈ range (a + 1), C (∑ i ∈ range (a + 1), c i j * (x : ℂ) ^ i) * X ^ j : ℂ[X]).eval
        (s : ℂ) := by
    intro x s
    rw [eval_finsetSum]; unfold poly2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
  have d1 : ∀ y : ℝ, (∑ i ∈ range (a + 1),
      C (∑ j ∈ range (a + 1), c i j * (y : ℂ) ^ j) * X ^ i : ℂ[X]).natDegree ≤ a := fun y =>
    natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have d2 : ∀ x : ℝ, (∑ j ∈ range (a + 1),
      C (∑ i ∈ range (a + 1), c i j * (x : ℂ) ^ i) * X ^ j : ℂ[X]).natDegree ≤ a := fun x =>
    natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have l1 : ‖poly2 a c (z.1, z.2) - poly2 a c (g.1, z.2)‖ ≤
      S * (4 * (a : ℝ) ^ 2 / L) * |z.1 - g.1| := by
    rw [e1, e1]
    have := lip_of_bound (d1 z.2) hS (show x₀ < x₀ + L by linarith)
      (fun s hs => by rw [← e1]; exact hb _ ⟨hs, hz2⟩) hz1 hg1
    rwa [add_sub_cancel_left] at this
  have l2 : ‖poly2 a c (g.1, z.2) - poly2 a c (g.1, g.2)‖ ≤
      S * (4 * (a : ℝ) ^ 2 / L) * |z.2 - g.2| := by
    rw [e2, e2]
    have := lip_of_bound (d2 g.1) hS (show y₀ < y₀ + L by linarith)
      (fun s hs => by rw [← e2]; exact hb _ ⟨hg1, hs⟩) hz2 hg2
    rwa [add_sub_cancel_left] at this
  have tri := norm_sub_le_norm_sub_add_norm_sub (poly2 a c (z.1, z.2)) (poly2 a c (g.1, z.2))
    (poly2 a c (g.1, g.2))
  simp only [Prod.mk.eta] at tri l1 l2
  linarith

/-- **(eq:net)**: `sup_Q |P| ≤ 2 max_{net} |P|`. -/
theorem net_bound (a : ℕ) (c : ℕ → ℕ → ℂ) {x₀ y₀ L δ : ℝ} (hL : 0 < L) (G : Set (ℝ × ℝ))
    (hcov : ∀ z ∈ sq x₀ y₀ L, ∃ g ∈ G, g ∈ sq x₀ y₀ L ∧ |z.1 - g.1| ≤ δ ∧ |z.2 - g.2| ≤ δ)
    (hδ : 16 * (a : ℝ) ^ 2 * δ ≤ L) {m : ℝ}
    (hG : ∀ g ∈ G, g ∈ sq x₀ y₀ L → ‖poly2 a c g‖ ≤ m) :
    ∀ z ∈ sq x₀ y₀ L, ‖poly2 a c z‖ ≤ 2 * m := by
  have hcpt : IsCompact (sq x₀ y₀ L) := isCompact_Icc.prod isCompact_Icc
  have hne : (sq x₀ y₀ L).Nonempty :=
    ⟨(x₀, y₀), ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩⟩
  obtain ⟨zs, hzs, hmax⟩ := hcpt.exists_isMaxOn hne
    (continuous_norm.comp (continuous_poly2 a c)).continuousOn
  have hmax' : ∀ z ∈ sq x₀ y₀ L, ‖poly2 a c z‖ ≤ ‖poly2 a c zs‖ := fun z hz => hmax hz
  obtain ⟨g, hgG, hgQ, h1, h2⟩ := hcov zs hzs
  have hmg := hG g hgG hgQ
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hmg
  intro z hz
  refine (hmax' z hz).trans ?_
  rcases (norm_nonneg (poly2 a c zs)).eq_or_lt with h0 | hpos
  · rw [← h0]; linarith
  · have hl := poly2_lip a c hL hpos hmax' hzs hgQ
    have htri := norm_sub_norm_le (poly2 a c zs) (poly2 a c g)
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h1
    have hfac : 4 * (a : ℝ) ^ 2 / L * (|zs.1 - g.1| + |zs.2 - g.2|) ≤ 1 / 2 := by
      have h3 : 4 * (a : ℝ) ^ 2 / L * (|zs.1 - g.1| + |zs.2 - g.2|) ≤
          4 * (a : ℝ) ^ 2 / L * (2 * δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : 4 * (a : ℝ) ^ 2 / L * (2 * δ) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hL]; linarith
      linarith
    have h5 : ‖poly2 a c zs‖ * (4 * (a : ℝ) ^ 2 / L) * (|zs.1 - g.1| + |zs.2 - g.2|) ≤
        ‖poly2 a c zs‖ * (1 / 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfac hpos.le
    linarith

/-- **Second half of (eq:grid)**: if `g` differs on `Q` by ≤ η from a polynomial of degree ≤ a in each coordinate,
then `sup_Q |g| ≤ 2 max_{net} |g| + 3η`. -/
theorem grid_bound (a : ℕ) (c : ℕ → ℕ → ℂ) {x₀ y₀ L δ : ℝ} (hL : 0 < L) (G : Set (ℝ × ℝ))
    (hcov : ∀ z ∈ sq x₀ y₀ L, ∃ g ∈ G, g ∈ sq x₀ y₀ L ∧ |z.1 - g.1| ≤ δ ∧ |z.2 - g.2| ≤ δ)
    (hδ : 16 * (a : ℝ) ^ 2 * δ ≤ L) (f : ℝ × ℝ → ℂ) {η m : ℝ}
    (happ : ∀ z ∈ sq x₀ y₀ L, ‖f z - poly2 a c z‖ ≤ η)
    (hG : ∀ g ∈ G, g ∈ sq x₀ y₀ L → ‖f g‖ ≤ m) :
    ∀ z ∈ sq x₀ y₀ L, ‖f z‖ ≤ 2 * m + 3 * η := by
  have hP : ∀ g ∈ G, g ∈ sq x₀ y₀ L → ‖poly2 a c g‖ ≤ m + η := by
    intro g hg hgQ
    have h1 := happ g hgQ
    have h2 := hG g hg hgQ
    have h3 := norm_sub_norm_le (poly2 a c g) (f g)
    rw [norm_sub_rev] at h3
    linarith
  intro z hz
  have h1 := net_bound a c hL G hcov hδ hP z hz
  have h2 := happ z hz
  have h3 := norm_sub_norm_le (f z) (poly2 a c z)
  linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.net_bound
#print axioms PaperVerify.IM8.grid_bound
