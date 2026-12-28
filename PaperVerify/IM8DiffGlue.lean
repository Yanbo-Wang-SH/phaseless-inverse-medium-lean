import PaperVerify.IM8VecMarkov

/-!
# Assembling lem:diff (first order)

* **`norm_deriv_le`**: `s ↦ ‖w(s)‖` differentiable at `s₀` (derivative `v`) and `w` differentiable at `s₀`
  (derivative `w′`) ⇒ `|v| ≤ ‖w′‖`; the norm being Lipschitz, the derivative of `𝒱` is bounded by the norm of the
  derivative of the exterior product.
* `vec_markov_scaled`: if `‖F‖ ≤ B` on the disc (`B > 0`), the bound of `vec_markov` is multiplied by `B`:
  `‖F′(x)‖ ≤ (M + 2B2^{−N})·2N²/r + 2B2^{−N}/r`.
* **`arc_rescale`**: `f(s) = G(s/h)` ⇒ `f′(s) = h^{−1}G′(s/h)`; this is the factor `h^{−j}` from the return to arc
  length (`j = 1`).
* **`lem_diff_first`**: the three combined, with segment parameter `τ = s/h`: `G` holomorphic in a complex disc in
  `τ`, `‖G‖ ≤ B`, and `‖G‖ ≤ M` on the real interval ⇒ the arc length derivative is
  `≤ h^{−1}[(M + 2B2^{−N})·2N²/r + 2B2^{−N}/r]`; with `N ≍ n^{10}`, `B = e^{O(k₀ log n)}`, `M ≥ e^{−n⁸}` this is
  `poly·h^{−1}M`.
-/

open Metric Filter Topology

namespace PaperVerify.IM8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem norm_deriv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℝ → F} {w' : F}
    {v s₀ : ℝ} (hv : HasDerivAt (fun s => ‖w s‖) v s₀) (hw : HasDerivAt w w' s₀) :
    |v| ≤ ‖w'‖ := by
  have key : ∀ ε > 0, |v| ≤ ‖w'‖ + ε := by
    intro ε hε
    have ho := (hasDerivAt_iff_isLittleO.mp hw).bound hε
    have hlip : ∀ᶠ s in 𝓝 s₀, ‖‖w s‖ - ‖w s₀‖‖ ≤ (‖w'‖ + ε) * ‖s - s₀‖ := by
      filter_upwards [ho] with s hs
      calc ‖‖w s‖ - ‖w s₀‖‖ ≤ ‖w s - w s₀‖ := by
            rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _
        _ = ‖(w s - w s₀ - (s - s₀) • w') + (s - s₀) • w'‖ := by congr 1; abel
        _ ≤ ‖w s - w s₀ - (s - s₀) • w'‖ + ‖(s - s₀) • w'‖ := norm_add_le _ _
        _ ≤ ε * ‖s - s₀‖ + ‖s - s₀‖ * ‖w'‖ := by rw [norm_smul]; linarith
        _ = (‖w'‖ + ε) * ‖s - s₀‖ := by ring
    have := hv.le_of_lip' (by positivity) hlip
    rwa [Real.norm_eq_abs] at this
  by_contra hlt
  push_neg at hlt
  have := key ((|v| - ‖w'‖) / 2) (by linarith)
  linarith

theorem vec_markov_scaled {F : ℂ → E} {c R r M B : ℝ} (hr : 0 < r) (hrR : 4 * r ≤ R) (hB : 0 < B)
    (hF : DifferentiableOn ℂ F (closedBall (c : ℂ) R))
    (hBd : ∀ z ∈ closedBall (c : ℂ) R, ‖F z‖ ≤ B)
    (hM : ∀ t : ℝ, |t - c| ≤ r → ‖F t‖ ≤ M) (N : ℕ) {x : ℝ} (hx : |x - c| ≤ r) :
    ‖deriv F x‖ ≤ (M + 2 * B * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) +
      2 * B * (1 / 2 : ℝ) ^ N / r := by
  set G : ℂ → E := fun z => (B⁻¹ : ℂ) • F z with hGdef
  have hG : DifferentiableOn ℂ G (closedBall (c : ℂ) R) := hF.const_smul _
  have hBi : ‖(B⁻¹ : ℂ)‖ = B⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  have hGb : ∀ z ∈ closedBall (c : ℂ) R, ‖G z‖ ≤ 1 := by
    intro z hz
    rw [hGdef, norm_smul, hBi, inv_mul_le_iff₀ hB, mul_one]; exact hBd z hz
  have hGM : ∀ t : ℝ, |t - c| ≤ r → ‖G t‖ ≤ B⁻¹ * M := by
    intro t ht
    rw [hGdef, norm_smul, hBi]; exact mul_le_mul_of_nonneg_left (hM t ht) (by positivity)
  have h := vec_markov hr hrR hG hGb hGM N hx
  have hxin : (x : ℂ) ∈ ball (c : ℂ) R := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hdiff : DifferentiableAt ℂ F x :=
    (hF.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hxin)
  have hd : deriv G x = (B⁻¹ : ℂ) • deriv F x := deriv_const_smul _ hdiff
  rw [hd, norm_smul, hBi] at h
  have hB' : B * B⁻¹ = 1 := mul_inv_cancel₀ hB.ne'
  have h2 := mul_le_mul_of_nonneg_left h hB.le
  rw [← mul_assoc, hB', one_mul] at h2
  calc ‖deriv F x‖ ≤ B * ((B⁻¹ * M + 2 * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) +
        2 * (1 / 2 : ℝ) ^ N / r) := h2
    _ = _ := by field_simp

theorem arc_rescale {G : ℂ → E} {G' : E} {h : ℝ} (hh : h ≠ 0) {s : ℂ}
    (hG : HasDerivAt G G' (s / h)) :
    HasDerivAt (fun s : ℂ => G (s / h)) ((h : ℂ)⁻¹ • G') s := by
  have h1 : HasDerivAt (fun s : ℂ => s / h) (1 / (h : ℂ)) s := (hasDerivAt_id s).div_const _
  have := hG.scomp s h1
  rw [one_div] at this
  exact this

theorem lem_diff_first {G : ℂ → E} {c R r M B h : ℝ} (hr : 0 < r) (hrR : 4 * r ≤ R) (hB : 0 < B)
    (hh : 0 < h) (hG : DifferentiableOn ℂ G (closedBall (c : ℂ) R))
    (hBd : ∀ z ∈ closedBall (c : ℂ) R, ‖G z‖ ≤ B)
    (hM : ∀ t : ℝ, |t - c| ≤ r → ‖G t‖ ≤ M) (N : ℕ) {s : ℝ} (hs : |s / h - c| ≤ r) :
    ‖deriv (fun s : ℂ => G (s / h)) s‖ ≤
      h⁻¹ * ((M + 2 * B * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) + 2 * B * (1 / 2 : ℝ) ^ N / r) := by
  have hxin : ((s / h : ℝ) : ℂ) ∈ ball (c : ℂ) R := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hdiff : DifferentiableAt ℂ G ((s / h : ℝ) : ℂ) :=
    (hG.mono ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hxin)
  have hcast : ((s : ℂ) / (h : ℂ)) = ((s / h : ℝ) : ℂ) := by push_cast; ring
  have hder := arc_rescale (G := G) (s := (s : ℂ)) hh.ne' (by rw [hcast]; exact hdiff.hasDerivAt)
  rw [hder.deriv, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (vec_markov_scaled hr hrR hB hG hBd hM N hs) (by positivity)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.norm_deriv_le
#print axioms PaperVerify.IM8.lem_diff_first
