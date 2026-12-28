import PaperVerify.IM8ChordHolo
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# th:phase, step 1: complex extension and uniform lower bound for the radicand `Q(u) = D(u)·D(u)`

`f(u) = χ(p + uv)` (the chart along a complex line, with values in `ℂⁿ`), `D = dslope f 0`
(for `u ≠ 0`, `D(u) = (f(u) − f(0))/u = ∫₀¹ dχ(p+τuv)v dτ`; `D(0) = f′(0) = dχ(p)v`).
* `chord_D_holo`: `f` holomorphic on a disk ⇒ `D` holomorphic (removable singularity), `f(u) − f(0) = u·D(u)`;
* `chord_D_near`: `‖f′(z) − f′(0)‖ ≤ L|z|` ⇒ `‖D(u) − f′(0)‖ ≤ L|u|`;
* `q_near`: `‖D − d₀‖ ≤ ε`, `‖d₀‖ ≤ M` ⇒ `|D·D − d₀·d₀| ≤ n ε(2M+ε)`;
* **`chord_sigma`**: `d₀·d₀ = q₀ > 0`, `n L|u|(2M + L|u|) ≤ q₀/2` ⇒ `σ(u) = u Q(u)^{1/2}` is holomorphic at `u`,
  `σ² = u²Q`, and `|Q(u) − q₀| ≤ q₀/2` (so the radicand has positive real part bounded away from zero; the
  required `a` depends only on `L, M, q₀, n` and not on `p, v`, which is the uniformity obtained by compactness
  in the paper).
-/

open Complex Metric

namespace PaperVerify.IM8

variable {n : ℕ}

theorem chord_D_holo {f : ℂ → (Fin n → ℂ)} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball 0 ρ)) :
    DifferentiableOn ℂ (dslope f 0) (ball 0 ρ) ∧ ∀ u, f u - f 0 = u • dslope f 0 u := by
  refine ⟨(differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hρ))).mpr hf, fun u => ?_⟩
  have := sub_smul_dslope f 0 u
  rw [sub_zero] at this; exact this.symm

theorem chord_D_near {f : ℂ → (Fin n → ℂ)} {ρ L : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 ρ))
    (hL : ∀ z ∈ ball (0 : ℂ) ρ, ‖deriv f z - deriv f 0‖ ≤ L * ‖z‖) {u : ℂ} (hu : ‖u‖ < ρ) :
    ‖dslope f 0 u - deriv f 0‖ ≤ L * ‖u‖ := by
  by_cases h0 : u = 0
  · subst h0; simp [dslope_same]
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr h0
  have hL0 : 0 ≤ L := by
    have := hL u (mem_ball_zero_iff.mpr hu)
    by_contra hneg; push_neg at hneg
    have : L * ‖u‖ < 0 := mul_neg_of_neg_of_pos hneg hu0
    linarith [norm_nonneg (deriv f u - deriv f 0)]
  set d0 := deriv f 0
  set h : ℂ → (Fin n → ℂ) := fun z => f z - z • d0
  have hsub : closedBall (0 : ℂ) ‖u‖ ⊆ ball 0 ρ := closedBall_subset_ball hu
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) ‖u‖, DifferentiableAt ℂ h z := by
    intro z hz
    have := (hf z (hsub hz)).differentiableAt (isOpen_ball.mem_nhds (hsub hz))
    exact this.sub (differentiableAt_id.smul_const d0)
  have hder : ∀ z ∈ closedBall (0 : ℂ) ‖u‖, ‖deriv h z‖ ≤ L * ‖u‖ := by
    intro z hz
    have hfz := ((hf z (hsub hz)).differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt
    have hh : HasDerivAt h (deriv f z - (1 : ℂ) • d0) z :=
      hfz.sub ((hasDerivAt_id z).smul_const d0)
    rw [hh.deriv, one_smul]
    refine (hL z (hsub hz)).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa using hz) hL0
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hder (convex_closedBall 0 ‖u‖)
    (mem_closedBall_self (norm_nonneg u)) (mem_closedBall_zero_iff.mpr le_rfl)
  have hh0 : h u - h 0 = u • (dslope f 0 u - d0) := by
    have := sub_smul_dslope f 0 u
    rw [sub_zero] at this
    simp only [h, zero_smul, sub_zero, smul_sub, this]; abel
  rw [hh0, norm_smul, sub_zero] at hmv
  have := le_of_mul_le_mul_left (by linarith [hmv] : ‖u‖ * ‖dslope f 0 u - d0‖ ≤ ‖u‖ * (L * ‖u‖))
    hu0
  exact this

theorem q_near (D d0 : Fin n → ℂ) {ε M : ℝ} (hD : ‖D - d0‖ ≤ ε) (hM : ‖d0‖ ≤ M) :
    ‖∑ i, D i * D i - ∑ i, d0 i * d0 i‖ ≤ n * (ε * (2 * M + ε)) := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ i, (D i * D i - d0 i * d0 i)‖ ≤ ∑ i, ‖D i * D i - d0 i * d0 i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ε * (2 * M + ε) := by
        apply Finset.sum_le_sum; intro i _
        have h1 : ‖D i - d0 i‖ ≤ ε := (norm_le_pi_norm (D - d0) i).trans hD
        have h2 : ‖d0 i‖ ≤ M := (norm_le_pi_norm d0 i).trans hM
        have h3 : ‖D i + d0 i‖ ≤ 2 * M + ε := by
          calc ‖D i + d0 i‖ = ‖(D i - d0 i) + 2 * d0 i‖ := by ring_nf
            _ ≤ ‖D i - d0 i‖ + ‖(2 : ℂ) * d0 i‖ := norm_add_le _ _
            _ ≤ 2 * M + ε := by rw [norm_mul]; norm_num; linarith
        rw [show D i * D i - d0 i * d0 i = (D i - d0 i) * (D i + d0 i) by ring, norm_mul]
        exact mul_le_mul h1 h3 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = n * (ε * (2 * M + ε)) := by simp

/-- **The signed chord length of th:phase, step 1, is holomorphic on a uniform disk**. -/
theorem chord_sigma {f : ℂ → (Fin n → ℂ)} {ρ L M q0 : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball 0 ρ))
    (hL : ∀ z ∈ ball (0 : ℂ) ρ, ‖deriv f z - deriv f 0‖ ≤ L * ‖z‖)
    (hM : ‖deriv f 0‖ ≤ M) (hq0 : 0 < q0) (hd0 : ∑ i, deriv f 0 i * deriv f 0 i = (q0 : ℂ))
    {u : ℂ} (hu : ‖u‖ < ρ) (hsmall : n * (L * ‖u‖ * (2 * M + L * ‖u‖)) ≤ q0 / 2) :
    let Q : ℂ → ℂ := fun z => ∑ i, dslope f 0 z i * dslope f 0 z i
    ‖Q u - q0‖ ≤ q0 / 2 ∧ f u - f 0 = u • dslope f 0 u ∧
      DifferentiableAt ℂ (fun z => z * Q z ^ ((2 : ℂ)⁻¹)) u ∧
      (u * Q u ^ ((2 : ℂ)⁻¹)) ^ 2 = u ^ 2 * Q u := by
  intro Q
  obtain ⟨hD, hfac⟩ := chord_D_holo hρ hf
  have hnear : ‖Q u - q0‖ ≤ q0 / 2 := by
    have := q_near (dslope f 0 u) (deriv f 0) (chord_D_near hf hL hu) hM
    rw [hd0] at this; exact this.trans hsmall
  have hmem : ball (0 : ℂ) ρ ∈ nhds u := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)
  have hQ : DifferentiableAt ℂ Q u := by
    have hDu := (hD u (mem_ball_zero_iff.mpr hu)).differentiableAt hmem
    have hi : ∀ i, DifferentiableAt ℂ (fun z => dslope f 0 z i) u := fun i =>
      (differentiableAt_pi.mp hDu) i
    simp only [Q]
    exact DifferentiableAt.fun_sum (fun i _ => (hi i).mul (hi i))
  exact ⟨hnear, hfac u, chord_holo hq0 hQ hnear⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.chord_D_near
#print axioms PaperVerify.IM8.q_near
#print axioms PaperVerify.IM8.chord_sigma
