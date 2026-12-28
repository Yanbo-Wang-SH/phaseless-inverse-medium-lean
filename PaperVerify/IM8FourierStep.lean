import PaperVerify.IM8UCP

/-!
# The Fourier step for input (b) of lem:analytic (Hilbert basis form)

* `hilbert_vanish`: `b` a Hilbert basis, `σ_i ⟨b_i,w⟩ = ⟨b_i,g⟩`, `|σ_i| ≥ c`, `‖g‖ ≤ K‖w‖`, `K < c`
  ⇒ `w = 0` (Parseval for `w`, Bessel for `g`).
* `fourier_step`: indices `m ∈ ℤ³`, multipliers `σ_m(τ) = −|ξ_m|² + τ² + k² + 2iτξ_{m,1}`,
  `ξ_{m,1} = (π/a)(m₁ + 1/2)`; if the relation above holds for every `τ ≥ 0` (`g = −q w_τ`, `K = ‖q‖_∞`),
  then there is `τ` (namely `τ = a(‖q‖_∞+1)/π`) with `w_τ = 0`. This is the choice of large `τ` that gives `v = 0`
  in the paper.
-/

namespace PaperVerify.IM8

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hilbert_vanish {ι : Type*} (b : HilbertBasis ι ℂ H) (σ : ι → ℂ) {c K : ℝ}
    (hK : 0 ≤ K) (hcK : K < c) (hσ : ∀ i, c ≤ ‖σ i‖) {w g : H}
    (heq : ∀ i, σ i * inner ℂ (b i) w = inner ℂ (b i) g) (hg : ‖g‖ ≤ K * ‖w‖) : w = 0 := by
  have hc0 : 0 < c := hK.trans_lt hcK
  have hpw : ‖w‖ ^ 2 = ∑' i, ‖inner ℂ (b i) w‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) (b.repr w)
    simp only [LinearIsometryEquiv.norm_map, HilbertBasis.repr_apply_apply] at h
    norm_num [Real.rpow_two] at h
    exact h
  have hsw : Summable fun i => ‖inner ℂ (b i) w‖ ^ 2 := b.orthonormal.inner_products_summable (x := w)
  have hsg : Summable fun i => ‖inner ℂ (b i) g‖ ^ 2 := b.orthonormal.inner_products_summable (x := g)
  have hbg := b.orthonormal.tsum_inner_products_le g
  have hlow : c ^ 2 * ‖w‖ ^ 2 ≤ ∑' i, ‖inner ℂ (b i) g‖ ^ 2 := by
    rw [hpw, ← tsum_mul_left]
    refine (hsw.mul_left _).tsum_le_tsum (fun i => ?_) hsg
    rw [← heq i, norm_mul, mul_pow]
    gcongr
    exact hσ i
  have h2 : c ^ 2 * ‖w‖ ^ 2 ≤ K ^ 2 * ‖w‖ ^ 2 := by
    calc c ^ 2 * ‖w‖ ^ 2 ≤ ∑' i, ‖inner ℂ (b i) g‖ ^ 2 := hlow
      _ ≤ ‖g‖ ^ 2 := hbg
      _ ≤ (K * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
      _ = K ^ 2 * ‖w‖ ^ 2 := by ring
  have hKc : K ^ 2 < c ^ 2 := by nlinarith
  have h0 : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w‖]
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)

/-- The multiplier `σ_m(τ)` of the paper. -/
noncomputable def sigmaM (a k τ : ℝ) (ξsq : (Fin 3 → ℤ) → ℝ) (m : Fin 3 → ℤ) : ℂ :=
  ((-ξsq m + τ ^ 2 + k ^ 2 : ℝ) : ℂ) + 2 * Complex.I * τ * (Real.pi / a * (m 0 + 1 / 2) : ℝ)

/-- **Fourier step**: `w_τ = 0` for `τ` large. -/
theorem fourier_step (b : HilbertBasis (Fin 3 → ℤ) ℂ H) {a k Qn : ℝ} (ha : 0 < a) (hQ : 0 ≤ Qn)
    (ξsq : (Fin 3 → ℤ) → ℝ) (w g : ℝ → H)
    (heq : ∀ τ, 0 ≤ τ → ∀ m, sigmaM a k τ ξsq m * inner ℂ (b m) (w τ) = inner ℂ (b m) (g τ))
    (hg : ∀ τ, ‖g τ‖ ≤ Qn * ‖w τ‖) : ∃ τ, 0 ≤ τ ∧ w τ = 0 := by
  set τ := a * (Qn + 1) / Real.pi
  have hτ : 0 ≤ τ := by positivity
  refine ⟨τ, hτ, hilbert_vanish b (sigmaM a k τ ξsq) (c := Qn + 1) hQ (by linarith) ?_ (heq τ hτ) (hg τ)⟩
  intro m
  have h1 := multiplier_im (k := k) ha hτ (m 0) (ξsq m)
  have hc : Real.pi * τ / a = Qn + 1 := by
    simp only [τ]; field_simp
  rw [hc] at h1
  exact h1.trans (Complex.abs_im_le_norm _)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.fourier_step
