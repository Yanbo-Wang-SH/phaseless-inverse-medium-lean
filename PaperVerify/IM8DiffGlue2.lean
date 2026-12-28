import PaperVerify.IM8DiffGlue

/-!
# Assembling lem:diff (second order)

* `arc_rescale_two`: `f(s) = G(s/h)` ⇒ `f″(s) = h^{−2}G″(s/h)` (`G` holomorphic in an open disc).
* **`lem_diff_second`**: `‖G‖ ≤ B` on the disc and `‖G‖ ≤ M` on the real interval ⇒
  `‖f″(s)‖ ≤ h^{−2}·B·Φ(B^{−1}M)`, where `Φ` is the right-hand side of `vec_markov_two`; this is the bound
  `poly·h^{−2}M` of the paper for `j = 2`.
-/

open Metric Filter Topology

namespace PaperVerify.IM8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem arc_rescale_two [CompleteSpace E] {G : ℂ → E} {c R h : ℝ} (hh : 0 < h)
    (hG : DifferentiableOn ℂ G (ball (c : ℂ) R)) {s : ℂ} (hs : s / h ∈ ball (c : ℂ) R) :
    deriv (deriv fun s : ℂ => G (s / h)) s = ((h : ℂ)⁻¹ * (h : ℂ)⁻¹) • deriv (deriv G) (s / h) := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hcont : Continuous fun s : ℂ => s / h := continuous_id.div_const _
  have hopen : IsOpen ((fun s : ℂ => s / h) ⁻¹' ball (c : ℂ) R) := isOpen_ball.preimage hcont
  have hev : (deriv fun s : ℂ => G (s / h)) =ᶠ[𝓝 s] fun s => (h : ℂ)⁻¹ • deriv G (s / h) := by
    filter_upwards [hopen.mem_nhds hs] with t ht
    have hd : DifferentiableAt ℂ G (t / h) := hG.differentiableAt (isOpen_ball.mem_nhds ht)
    exact (arc_rescale (h := h) hh.ne' (by exact hd.hasDerivAt)).deriv
  rw [hev.deriv_eq]
  have hG' : DifferentiableOn ℂ (deriv G) (ball (c : ℂ) R) := hG.deriv isOpen_ball
  have hd2 : DifferentiableAt ℂ (deriv G) (s / h) := hG'.differentiableAt (isOpen_ball.mem_nhds hs)
  have h2 := (arc_rescale (G := deriv G) (h := h) hh.ne' hd2.hasDerivAt).const_smul ((h : ℂ)⁻¹)
  rw [show (fun s : ℂ => (h : ℂ)⁻¹ • deriv G (s / h)) = ((h : ℂ)⁻¹ • fun s => deriv G (s / h))
    from rfl, h2.deriv, smul_smul]

theorem lem_diff_second [CompleteSpace E] {G : ℂ → E} {c R r M B h : ℝ} (hr : 0 < r)
    (hrR : 8 * r ≤ R) (hB : 0 < B) (hh : 0 < h) (hG : DifferentiableOn ℂ G (closedBall (c : ℂ) R))
    (hBd : ∀ z ∈ closedBall (c : ℂ) R, ‖G z‖ ≤ B)
    (hM : ∀ t : ℝ, |t - c| ≤ r → ‖G t‖ ≤ M) (N : ℕ) {s : ℝ} (hs : |s / h - c| ≤ r) :
    ‖deriv (deriv fun s : ℂ => G (s / h)) s‖ ≤ (h⁻¹ * h⁻¹) * (B *
      (2 / R * (((R / 2) * ((B⁻¹ * M + 2 * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) +
        2 * (1 / 2 : ℝ) ^ N / r) + 2 * (1 / 2 : ℝ) ^ N) * (2 * (N : ℝ) ^ 2 / r) +
        2 * (1 / 2 : ℝ) ^ N / r))) := by
  have hcast : ((s : ℂ) / (h : ℂ)) = ((s / h : ℝ) : ℂ) := by push_cast; ring
  have hin : ((s / h : ℝ) : ℂ) ∈ ball (c : ℂ) R := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  rw [arc_rescale_two hh (hG.mono ball_subset_closedBall) (by rw [hcast]; exact hin), hcast,
    norm_smul]
  have hhn : ‖((h : ℂ)⁻¹ * (h : ℂ)⁻¹)‖ = h⁻¹ * h⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  rw [hhn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- apply vec_markov_two to B⁻¹G
  set H : ℂ → E := fun z => (B⁻¹ : ℂ) • G z with hHdef
  have hBi : ‖(B⁻¹ : ℂ)‖ = B⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  have hH : DifferentiableOn ℂ H (closedBall (c : ℂ) R) := hG.const_smul _
  have hHb : ∀ z ∈ closedBall (c : ℂ) R, ‖H z‖ ≤ 1 := by
    intro z hz; rw [hHdef, norm_smul, hBi, inv_mul_le_iff₀ hB, mul_one]; exact hBd z hz
  have hHM : ∀ t : ℝ, |t - c| ≤ r → ‖H t‖ ≤ B⁻¹ * M := by
    intro t ht; rw [hHdef, norm_smul, hBi]; exact mul_le_mul_of_nonneg_left (hM t ht) (by positivity)
  have hvm := vec_markov_two hr hrR hH hHb hHM N hs
  have hGo : DifferentiableOn ℂ G (ball (c : ℂ) R) := hG.mono ball_subset_closedBall
  have hev : deriv H =ᶠ[𝓝 ((s / h : ℝ) : ℂ)] fun z => (B⁻¹ : ℂ) • deriv G z := by
    filter_upwards [isOpen_ball.mem_nhds hin] with z hz
    exact deriv_const_smul _ (hGo.differentiableAt (isOpen_ball.mem_nhds hz))
  have hd2 : DifferentiableAt ℂ (deriv G) ((s / h : ℝ) : ℂ) :=
    (hGo.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hin)
  rw [hev.deriv_eq, show (fun z => (B⁻¹ : ℂ) • deriv G z) = ((B⁻¹ : ℂ) • deriv G) from rfl,
    (hd2.hasDerivAt.const_smul (B⁻¹ : ℂ)).deriv, norm_smul, hBi] at hvm
  have h2 := mul_le_mul_of_nonneg_left hvm hB.le
  rwa [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul] at h2

end PaperVerify.IM8

#print axioms PaperVerify.IM8.arc_rescale_two
#print axioms PaperVerify.IM8.lem_diff_second
