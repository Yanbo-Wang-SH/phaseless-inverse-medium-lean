import PaperVerify.IM8TrStep1
import PaperVerify.IM8TrStep2
import PaperVerify.IM8LinAlg
import PaperVerify.IM8Inner
import PaperVerify.IM8SphArea
import PaperVerify.IM3Split

/-!
# lem:trace (Outer traces)

Two sphere radii `ρ₁, ρ₂ ∈ [R/2,R]`, `|ρ₁-ρ₂| ≤ n^{-3}`; the nets `𝒩ᵢ` are finite, lie on the spheres and have
covering radius `n^{-10}`.
Columns `T : ℝ³ → (p ⊕ q → ℝ)` (`p` is the selected subfamily `B`), `E₁ = e^{p₁}`, `E_{2.3} = e^{p₂₃}`,
`E_{2.8} = e^{p₂₈}`.
**`lem_trace`**: if `N` is symmetric with zero `q×q` block and `|T(z)NT(w)ᵗ| ≤ η` (`w` a net point, `z` on the
spheres, `|z-w| ≤ 10n^{-3}`), then `‖N‖_F ≤ E_{2.8} η`.
-/

open Matrix Metric Set MeasureTheory
open PaperVerify.IM3

namespace PaperVerify.IM8

/-- Chains on the unit sphere. -/
theorem unit_chain {M : ℕ} (hM : 0 < M) {v : ℝ} (hv : 4 * Real.pi ≤ v * M) (x y : {u : E3 // ‖u‖ = 1}) :
    ∃ c : ℕ → {u : E3 // ‖u‖ = 1}, c 0 = x ∧ c M = y ∧ ∀ i, dist (c i).1 (c (i + 1)).1 ≤ v / 2 := by
  obtain ⟨n, e1, e2, hF, hx, θ, hθ, hy⟩ := exists_frame3 one_pos x.2 y.2
  erw [one_smul] at hx hy
  have g1 : ‖e1‖ = 1 := by rw [norm_eq_sqrt_real_inner, hF.h11, Real.sqrt_one]
  have g3 : ‖n‖ = 1 := by rw [norm_eq_sqrt_real_inner, hF.nn, Real.sqrt_one]
  set γ : ℝ → E3 := fun t => Real.cos t • n + Real.sin t • e1 with hγ
  have hγn : ∀ t, ‖γ t‖ = 1 := by
    intro t
    have : inner ℝ (γ t) (γ t) = 1 := by
      simp only [hγ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hF.h11, hF.nn, hF.n1, real_inner_comm n e1]
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [norm_eq_sqrt_real_inner, this, Real.sqrt_one]
  have hγl : ∀ s t, dist (γ s) (γ t) ≤ 2 * |s - t| := by
    intro s t
    have e : γ s - γ t = (Real.cos s - Real.cos t) • n + (Real.sin s - Real.sin t) • e1 := by simp only [hγ, sub_smul]; abel
    rw [dist_eq_norm, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, g1, g3, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [Real.abs_cos_sub_cos_le s t, Real.abs_sin_sub_sin_le s t]
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨fun i => ⟨γ (min (i : ℝ) M / M * θ), hγn _⟩, ?_, ?_, fun i => ?_⟩
  · apply Subtype.ext
    rw [hx]; simp [hγ, hM'.le]
  · apply Subtype.ext
    rw [hy]; simp [hγ, hM'.ne']
  · refine (hγl _ _).trans ?_
    have h1 : |min (i : ℝ) M - min ((i + 1 : ℕ) : ℝ) M| ≤ 1 := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      simp
    have h2 : |θ| ≤ Real.pi := abs_le.mpr hθ
    have e : min (i : ℝ) M / M * θ - min ((i + 1 : ℕ) : ℝ) M / M * θ = (min (i : ℝ) M - min ((i + 1 : ℕ) : ℝ) M) * θ / M := by ring
    rw [e, abs_div, abs_mul, abs_of_pos hM']
    have h3 : |min (i : ℝ) M - min ((i + 1 : ℕ) : ℝ) M| * |θ| / M ≤ 1 * Real.pi / M := by gcongr
    have h4 : 1 * Real.pi / M ≤ v / 4 := by rw [div_le_iff₀ hM']; linarith
    linarith

/-- The trace condition and the extension condition. -/
structure TraceHyp {p q : Type*} [Fintype p] [Fintype q] (R d C₀ : ℝ) (a n : ℕ) (p₁ : ℝ) (ρ₁ ρ₂ : ℝ) (N₁ N₂ : Finset E3)
    (T : E3 → p ⊕ q → ℝ) (Fc : ℝ → p → (Fin 3 → ℂ) → ℂ) : Prop where
  r1 : R / 2 ≤ ρ₁ ∧ ρ₁ ≤ R
  r2 : R / 2 ≤ ρ₂ ∧ ρ₂ ≤ R
  r12 : |ρ₁ - ρ₂| ≤ (n : ℝ) ^ (-3 : ℤ)
  card : (Fintype.card (p ⊕ q) : ℝ) ≤ C₀ * (n : ℝ) ^ a
  c1 : (N₁.card : ℝ) ≤ C₀ * (n : ℝ) ^ a
  c2 : (N₂.card : ℝ) ≤ C₀ * (n : ℝ) ^ a
  s1 : ∀ w ∈ N₁, ‖w‖ = ρ₁
  s2 : ∀ w ∈ N₂, ‖w‖ = ρ₂
  v1 : ∀ x : E3, ‖x‖ = ρ₁ → ∃ w ∈ N₁, dist w x ≤ (n : ℝ) ^ (-10 : ℤ)
  v2 : ∀ x : E3, ‖x‖ = ρ₂ → ∃ w ∈ N₂, dist w x ≤ (n : ℝ) ^ (-10 : ℤ)
  cont : ∀ ρ, ρ = ρ₁ ∨ ρ = ρ₂ → ∀ j, Continuous fun η : S2 => T (ρ • (η : E3)) j
  bd : ∀ z : E3, ‖z‖ = ρ₁ ∨ ‖z‖ = ρ₂ → ∀ j, |T z j| ≤ Real.exp p₁
  low : ∀ b : p ⊕ q → ℝ, Real.exp (-(2 * p₁)) * (b ⬝ᵥ b) ≤
    ∫ η : S2, ((T (ρ₁ • (η : E3)) ⬝ᵥ b) ^ 2 + (T (ρ₂ • (η : E3)) ⬝ᵥ b) ^ 2) ∂sigma2
  tube : ∀ ρ, ρ = ρ₁ ∨ ρ = ρ₂ → ∀ i, Tube (Fc ρ i) ρ d (Real.exp p₁) ∧ ∀ x : E3, ‖x‖ = ρ → Fc ρ i (fun i => (x i : ℂ)) = T x (Sum.inl i)

theorem sig_real : sigma2.real univ = 4 * Real.pi := by
  first
    | exact sigma2_univ
    | (rw [Measure.real, sigma2_univ]; exact ENNReal.toReal_ofReal (by positivity))
    | (rw [sigma2_univ]; exact ENNReal.toReal_ofReal (by positivity))

/-- Integral of a bounded function. -/
theorem int_le {f : S2 → ℝ} {c : ℝ} (h : ∀ η, f η ≤ c) (h0 : ∀ η, 0 ≤ f η) : ∫ η, f η ∂sigma2 ≤ 4 * Real.pi * c := by
  have hc : 0 ≤ c ∨ IsEmpty S2 := by
    rcases isEmpty_or_nonempty S2 with h1 | h1
    · exact Or.inr h1
    · obtain ⟨η⟩ := h1; exact Or.inl ((h0 η).trans (h η))
  have h1 := norm_integral_le_of_norm_le_const (μ := sigma2) (f := f) (C := c)
    (Filter.Eventually.of_forall fun η => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 η)]; exact h η)
  rw [sig_real] at h1
  have := le_abs_self (∫ η, f η ∂sigma2)
  rw [Real.norm_eq_abs] at h1; linarith

section
/-- Smallest singular value of the selected columns at the net points of a small cap (conclusion of Step 1). -/
theorem cap_low {R d C₀ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hd : 0 < d) (hC₀ : 1 ≤ C₀) (a : ℕ) : ∃ (K : ℝ) (n₀ : ℕ), 1 ≤ K ∧ ∀ n ≥ n₀,
    ∀ (p q : Type) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q], ∀ p₁ p₂ p₂₃ : ℝ, 0 ≤ p₁ → K * (1 + p₁ + Real.log n) ≤ p₂ → p₂ ≤ n → K * p₂ * Real.log n ≤ p₂₃ →
    ∀ (ρ₁ ρ₂ : ℝ) (N₁ N₂ : Finset E3) (T : E3 → p ⊕ q → ℝ) (Fc : ℝ → p → (Fin 3 → ℂ) → ℂ),
      TraceHyp R d C₀ a n p₁ ρ₁ ρ₂ N₁ N₂ T Fc → ∀ x : E3, ‖x‖ = 1 → ∀ 𝒢 : Finset E3,
      (∀ w ∈ N₁, dist w (ρ₁ • x) ≤ R * (n : ℝ) ^ (-3 : ℤ) / 20 → w ∈ 𝒢) → (∀ w ∈ N₂, dist w (ρ₂ • x) ≤ R * (n : ℝ) ^ (-3 : ℤ) / 20 → w ∈ 𝒢) →
      ∀ g : p → ℝ, Real.exp (-p₂₃) ^ 2 * (g ⬝ᵥ g) ≤ ∑ w ∈ 𝒢, ((fun i => T w (Sum.inl i)) ⬝ᵥ g) ^ 2 := by
  obtain ⟨K₁, c, n₁, hK₁, hc, H⟩ := trace_sphere hR hR1 hd
  have hlC : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have haa : (0 : ℝ) ≤ a := a.cast_nonneg
  have hK1 : 1 ≤ K₁ * (Real.log C₀ + a + 1) + 2 / c + 1 := by
    have : 0 ≤ K₁ * (Real.log C₀ + a + 1) := by positivity
    have : 0 < 2 / c := by positivity
    linarith
  refine ⟨K₁ * (Real.log C₀ + a + 1) + 2 / c + 1, max n₁ 3, hK1, ?_⟩
  intro n hn p q _ _ _ _ p₁ p₂ p₂₃ hp1 h1 hp2n h2 ρ₁ ρ₂ N₁ N₂ T Fc HT x hx 𝒢 hg1 hg2 g
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log n with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hS : 0 ≤ 1 + p₁ + L := by linarith
  have hKa : 0 ≤ K₁ * (Real.log C₀ + a + 1) := by positivity
  have h2c : 0 < 2 / c := by positivity
  have hp2 : 0 ≤ p₂ := (by positivity : 0 ≤ (K₁ * (Real.log C₀ + a + 1) + 2 / c + 1) * (1 + p₁ + L)).trans h1
  by_contra hno
  push_neg at hno
  have hg0 : 0 < nm g := by
    rcases (nm_nonneg g).eq_or_lt with h0 | h0
    · exfalso
      have : g ⬝ᵥ g = 0 := by rw [← nm_sq, ← h0]; norm_num
      rw [this, mul_zero] at hno
      exact absurd hno (not_lt.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    · exact h0
  set P := p₁ + Real.log C₀ + a * L with hP
  have hP0 : 0 ≤ P := by positivity
  have hexpP : C₀ * (n : ℝ) ^ a * Real.exp p₁ = Real.exp P := by
    rw [hP, Real.exp_add, Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul, hL, Real.exp_log hn0]; ring
  have hKP : K₁ * (1 + P + L) ≤ p₂ := by
    refine le_trans ?_ h1
    have : 1 + P + L ≤ (Real.log C₀ + a + 1) * (1 + p₁ + L) := by
      rw [hP]; nlinarith [mul_nonneg hlC hp1, mul_nonneg hlC hL0, mul_nonneg haa hp1]
    calc K₁ * (1 + P + L) ≤ K₁ * ((Real.log C₀ + a + 1) * (1 + p₁ + L)) := by gcongr
      _ = K₁ * (Real.log C₀ + a + 1) * (1 + p₁ + L) := by ring
      _ ≤ _ := by gcongr; linarith
  have hKp : K₁ * p₂ * L ≤ p₂₃ := by
    refine le_trans ?_ h2
    have : K₁ ≤ K₁ * (Real.log C₀ + a + 1) + 2 / c + 1 := by nlinarith [mul_nonneg hK₁.le hlC, mul_nonneg hK₁.le haa]
    gcongr
  -- unit combination
  set F : ℝ → (Fin 3 → ℂ) → ℂ := fun ρ z => ∑ i, ((g i / nm g : ℝ) : ℂ) * Fc ρ i z with hF
  have hgi : ∀ i, |g i / nm g| ≤ 1 := by
    intro i
    rw [abs_div, abs_of_pos hg0, div_le_one hg0]
    exact PiLp.norm_apply_le (WithLp.toLp 2 g : EuclideanSpace ℝ p) i
  have hcp : (Fintype.card p : ℝ) ≤ C₀ * (n : ℝ) ^ a := by
    refine le_trans ?_ HT.card
    rw [Fintype.card_sum]; push_cast; have : (0 : ℝ) ≤ Fintype.card q := Nat.cast_nonneg _
    linarith
  have hTube : ∀ ρ, ρ = ρ₁ ∨ ρ = ρ₂ → Tube (F ρ) ρ d (Real.exp P) := by
    intro ρ hρ z hz
    refine ⟨DifferentiableAt.fun_sum fun i _ => ((HT.tube ρ hρ i).1 z hz).1.const_mul _, ?_⟩
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp p₁) fun i _ => ?_).trans ?_
    · rw [norm_mul, Complex.norm_real]
      calc _ ≤ 1 * Real.exp p₁ := mul_le_mul (hgi i) ((HT.tube ρ hρ i).1 z hz).2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [nsmul_eq_mul, Finset.card_univ, ← hexpP]; gcongr
  have hFr : ∀ ρ, ρ = ρ₁ ∨ ρ = ρ₂ → ∀ x : E3, ‖x‖ = ρ → F ρ (fun i => (x i : ℂ)) = ((((fun i => T x (Sum.inl i)) ⬝ᵥ g) / nm g : ℝ) : ℂ) := by
    intro ρ hρ x hx
    simp only [hF, dotProduct, Finset.sum_div]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(HT.tube ρ hρ i).2 x hx]; ring
  have hnode : ∀ w ∈ 𝒢, |((fun i => T w (Sum.inl i)) ⬝ᵥ g) / nm g| ≤ Real.exp (-p₂₃) := by
    intro w hw
    have h3 := (Finset.single_le_sum (f := fun w => ((fun i => T w (Sum.inl i)) ⬝ᵥ g) ^ 2) (fun _ _ => sq_nonneg _) hw).trans hno.le
    rw [← nm_sq, ← mul_pow] at h3
    rw [abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
    exact abs_le_of_sq_le_sq h3 (by positivity)
  have hdist : ∀ ρ, 0 < ρ → ‖ρ • x‖ = ρ := fun ρ hρ => by rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  have hr10 : 0 < ρ₁ := by linarith [HT.r1.1]
  have hr20 : 0 < ρ₂ := by linarith [HT.r2.1]
  have hn1 : n ≥ n₁ := (le_max_left _ _).trans hn
  have b1 := H n hn1 P p₂ p₂₃ hP0 hKP hp2n hKp ρ₁ HT.r1.1 HT.r1.2 (F ρ₁) (hTube _ (Or.inl rfl)) (N₁ : Set E3) HT.s1 HT.v1
    (ρ₁ • x) (hdist _ hr10) (fun w hw hwd => by
      rw [hFr _ (Or.inl rfl) w (HT.s1 w hw), Complex.norm_real]; exact hnode w (hg1 w hw hwd))
  have b2 := H n hn1 P p₂ p₂₃ hP0 hKP hp2n hKp ρ₂ HT.r2.1 HT.r2.2 (F ρ₂) (hTube _ (Or.inr rfl)) (N₂ : Set E3) HT.s2 HT.v2
    (ρ₂ • x) (hdist _ hr20) (fun w hw hwd => by
      rw [hFr _ (Or.inr rfl) w (HT.s2 w hw), Complex.norm_real]; exact hnode w (hg2 w hw hwd))
  set b : p ⊕ q → ℝ := Sum.elim (fun i => g i / nm g) 0 with hb
  have hTb : ∀ z, T z ⬝ᵥ b = ((fun i => T z (Sum.inl i)) ⬝ᵥ g) / nm g := by
    intro z
    simp only [hb, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hbb : b ⬝ᵥ b = 1 := by
    simp only [hb, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have : ∑ i, g i / nm g * (g i / nm g) = (g ⬝ᵥ g) / nm g ^ 2 := by
      rw [dotProduct, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, nm_sq, ← nm_sq, div_self (by positivity)]
  have hlow := HT.low b
  rw [hbb, mul_one] at hlow
  have hup : ∫ η : S2, ((T (ρ₁ • (η : E3)) ⬝ᵥ b) ^ 2 + (T (ρ₂ • (η : E3)) ⬝ᵥ b) ^ 2) ∂sigma2 ≤ 4 * Real.pi * (2 * Real.exp (-(c * p₂)) ^ 2) := by
    refine int_le (fun η => ?_) fun η => by positivity
    have hη : ‖(η : E3)‖ = 1 := norm_S2 η
    have e1 : ‖ρ₁ • (η : E3)‖ = ρ₁ := by rw [norm_smul, hη, mul_one, Real.norm_eq_abs, abs_of_pos hr10]
    have e2 : ‖ρ₂ • (η : E3)‖ = ρ₂ := by rw [norm_smul, hη, mul_one, Real.norm_eq_abs, abs_of_pos hr20]
    have f1 := b1 _ e1
    have f2 := b2 _ e2
    rw [hFr _ (Or.inl rfl) _ e1, Complex.norm_real, Real.norm_eq_abs, ← hTb] at f1
    rw [hFr _ (Or.inr rfl) _ e2, Complex.norm_real, Real.norm_eq_abs, ← hTb] at f2
    have g1 : (T (ρ₁ • (η : E3)) ⬝ᵥ b) ^ 2 ≤ Real.exp (-(c * p₂)) ^ 2 := by rw [← sq_abs]; gcongr
    have g2 : (T (ρ₂ • (η : E3)) ⬝ᵥ b) ^ 2 ≤ Real.exp (-(c * p₂)) ^ 2 := by rw [← sq_abs]; gcongr
    linarith
  have hcp2 : p₁ + 2 ≤ c * p₂ := by
    have : 2 / c * (1 + p₁ + L) ≤ p₂ := le_trans (by gcongr; linarith) h1
    have h5 := mul_le_mul_of_nonneg_left this hc.le
    have h6 : c * (2 / c * (1 + p₁ + L)) = 2 * (1 + p₁ + L) := by field_simp
    linarith
  have h7 : Real.exp (-(c * p₂)) ^ 2 ≤ Real.exp (-(2 * p₁)) * Real.exp (-4) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; apply Real.exp_le_exp.mpr; push_cast; linarith
  have h8 : Real.exp (-4) ≤ 1 / 30 := by
    have e1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, e1, inv_le_comm₀ (by positivity) (by norm_num)]
    have := Real.exp_one_gt_d9
    calc (1 / 30 : ℝ)⁻¹ ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr; linarith
  have h9 := Real.exp_pos (-(2 * p₁))
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h10 : 4 * Real.pi * (2 * Real.exp (-(c * p₂)) ^ 2) ≤ 4 * Real.pi * (2 * (Real.exp (-(2 * p₁)) * (1 / 30))) := by
    have : Real.exp (-(c * p₂)) ^ 2 ≤ Real.exp (-(2 * p₁)) * (1 / 30) := h7.trans (by gcongr)
    gcongr
  have h11 : 4 * Real.pi * (2 * (Real.exp (-(2 * p₁)) * (1 / 30))) < Real.exp (-(2 * p₁)) := by nlinarith
  linarith

end

end PaperVerify.IM8

#print axioms PaperVerify.IM8.unit_chain
#print axioms PaperVerify.IM8.cap_low
