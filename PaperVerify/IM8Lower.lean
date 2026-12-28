import PaperVerify.IM8Size
import PaperVerify.IM8RotStrip

/-!
# th:lower (conditional version): combining lem:size and lem:rotation

* `EN_rot_period`, `EN_rot_half`: `E_N∘R_{2π/N} = E_N`, `E_N∘R_{π/N} = −E_N` (the two symmetries stated after
  (eq:examples) in the paper);
* **`th_lower_cond`**: `W q (x,y)` is the scattering kernel (the endpoints may be complex). Assume
  (A) for real-valued `q` with `H^s` norm `≤ M` and support in `K`, `W q` is holomorphic and `≤ Λ₀` in the
  `d`-tube around `{(O_tx,O_ty)}` (lem:analytic);
  (R) `q′ = q∘O_α` ⇒ `W q (O_αx,O_αy) = W q′ (x,y)`, i.e. (eq:rot).
  Then there exist `q_N^±` with `‖q_N^±‖_{H^s} ≤ M`, `1 + q_N^±/k² ≥ 1/2`, `‖q_N^+−q_N^-‖_{H^t} ≥ c_tN^{t−s}`,
  and `|W_{q_N^+} − W_{q_N^-}| ≤ Ce^{−bN}` on `Γ²`.
-/

open MeasureTheory SchwartzMap
open scoped Real ContDiff

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

variable {ψ : R3 → ℝ} {c : ℝ}

/-- Complexification of a real point. -/
def cx (x : R3) : Fin 3 → ℂ := fun i => (x i : ℂ)

theorem rotFun_add (α β : ℝ) (x : R3) : rotFun α (rotFun β x) = rotFun (α + β) x := by
  ext i; fin_cases i
  · show rotFun α (rotFun β x) 0 = rotFun (α + β) x 0
    rw [rotFun_0, rotFun_0, rotFun_0, rotFun_1, Real.cos_add, Real.sin_add]; ring
  · show rotFun α (rotFun β x) 1 = rotFun (α + β) x 1
    rw [rotFun_1, rotFun_1, rotFun_0, rotFun_1, Real.cos_add, Real.sin_add]; ring
  · show rotFun α (rotFun β x) 2 = rotFun (α + β) x 2
    rw [rotFun_2, rotFun_2, rotFun_2]

theorem EN_rot_period (hax : ∀ α x, ψ (rotFun α x) = ψ x) {N : ℕ} (hN : 1 ≤ N) (x : R3) :
    ENf ψ c N (rotFun (2 * π / N) x) = ENf ψ c N x := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [EN_rot hax, show (N : ℝ) * (2 * π / N) = 2 * π by field_simp]
  push_cast; rw [Complex.exp_two_pi_mul_I, one_mul]

theorem EN_rot_half (hax : ∀ α x, ψ (rotFun α x) = ψ x) {N : ℕ} (hN : 1 ≤ N) (x : R3) :
    ENf ψ c N (rotFun (π / N) x) = -ENf ψ c N x := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [EN_rot hax, show (N : ℝ) * (π / N) = π by field_simp, Complex.exp_pi_mul_I]; ring

/-- `q ∘ R_α` is again a Schwartz function. -/
theorem exists_rot (q : 𝓢(R3, ℂ)) (α : ℝ) : ∃ q' : 𝓢(R3, ℂ), ∀ x, q' x = q (rotFun α x) :=
  ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rotZ α).toContinuousLinearEquiv q, fun _ => rfl⟩

theorem th_lower_cond (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c)
    (hax : ∀ α x, ψ (rotFun α x) = ψ x) (hsupp : ∀ x, ψ x ≠ 0 → c ≤ rho2 x) (hne : ∃ x, ψ x ≠ 0)
    {K : Set R3} (hK : ∀ x, ψ x ≠ 0 → x ∈ K)
    (s : ℕ) {k M : ℝ} (hk : 0 < k) (hM : 0 < M)
    (W : 𝓢(R3, ℂ) → (Fin 3 → ℂ) × (Fin 3 → ℂ) → ℂ) {Γ : Set R3} {B d Λ₀ : ℝ} (hd : 0 < d)
    (hB : ∀ x ∈ Γ, ‖(fun i => x i : Fin 3 → ℝ)‖ ≤ B)
    (hA : ∀ q : 𝓢(R3, ℂ), hsr s q ≤ M ^ 2 → (∀ x, x ∉ K → q x = 0) → (∀ x, (q x).im = 0) →
      ∀ x ∈ Γ, ∀ y ∈ Γ, ∀ z w,
      (∃ t : ℝ, ‖z - Orot t (cx x)‖ < d ∧ ‖w - Orot t (cx y)‖ < d) →
        DifferentiableAt ℂ (W q) (z, w) ∧ ‖W q (z, w)‖ ≤ Λ₀)
    (hR : ∀ q q' : 𝓢(R3, ℂ), hsr s q ≤ M ^ 2 → (∀ x, x ∉ K → q x = 0) → (∀ x, (q x).im = 0) →
      ∀ α : ℝ,
      (∀ x, q' x = q (rotFun α x)) → ∀ x ∈ Γ, ∀ y ∈ Γ,
        W q (Orot α (cx x), Orot α (cx y)) = W q' (cx x, cx y)) :
    ∃ qp qm : ℕ → 𝓢(R3, ℂ),
      (∀ N, 1 ≤ N → hsr s (qp N) ≤ M ^ 2 ∧ hsr s (qm N) ≤ M ^ 2) ∧
      (∀ N x, x ∉ K → qp N x = 0 ∧ qm N x = 0) ∧
      (∀ N, 1 ≤ N → ∀ x, 1 / 2 ≤ 1 + (qp N x).re / k ^ 2 ∧ 1 / 2 ≤ 1 + (qm N x).re / k ^ 2) ∧
      (∀ t : ℝ, 0 ≤ t → ∃ ct : ℝ, 0 < ct ∧ ∀ N : ℕ, 1 ≤ N →
        ct * (N : ℝ) ^ (t - s) ≤ Real.sqrt (hsr t (qp N - qm N))) ∧
      ∃ b C : ℝ, 0 < b ∧ ∀ N : ℕ, 1 ≤ N → ∀ x ∈ Γ, ∀ y ∈ Γ,
        ‖W (qp N) (cx x, cx y) - W (qm N) (cx x, cx y)‖ ≤ C * Real.exp (-(b * N)) := by
  obtain ⟨γ, -, qp, qm, hval, hneg, -, hnorm, hhalf, hlow⟩ :=
    lem_size hψ hs hc hax hsupp hne s hk hM
  have hpK : ∀ N x, x ∉ K → qp N x = 0 := by
    intro N x hx
    have h0 : ψ x = 0 := by by_contra h; exact hx (hK x h)
    rw [hval]; simp [ENf, h0]
  have hre : ∀ N x, (qp N x).im = 0 := fun N x => by rw [hval]; exact Complex.ofReal_im _
  refine ⟨qp, qm, hnorm, fun N x hx => ⟨hpK N x hx, by rw [hneg]; simp [hpK N x hx]⟩, hhalf, hlow, ?_⟩
  -- bandwidth
  set B' := |B|
  have hB0 : 0 ≤ B' := abs_nonneg B
  set δ := Real.log (1 + d / (4 * (B' + 1)))
  have hfr : 0 < d / (4 * (B' + 1)) := by positivity
  have hδ : 0 < δ := Real.log_pos (by linarith)
  have hexp : Real.exp δ - 1 = d / (4 * (B' + 1)) := by
    rw [Real.exp_log (by linarith)]; ring
  have hsmall : ∀ x ∈ Γ, 2 * ‖(fun i => x i : Fin 3 → ℝ)‖ * (Real.exp δ - 1) < d := by
    intro x hx
    rw [hexp, mul_div_assoc', div_lt_iff₀ (by positivity)]
    have h1 := (hB x hx).trans (le_abs_self B)
    have h2 : ‖(fun i => x i : Fin 3 → ℝ)‖ * d ≤ B' * d := mul_le_mul_of_nonneg_right h1 hd.le
    nlinarith
  refine ⟨δ / 2, 4 * Λ₀ / (1 - Real.exp (-(2 * (δ / 2)))), by linarith, fun N hN x hx y hy => ?_⟩
  have hqN := (hnorm N hN).1
  refine lem_rotation_cond (fun i => x i) (fun i => y i) (F := W (qp N)) (d := d) (δ := δ)
    (hA (qp N) hqN (hpK N) (hre N) x hx y hy) (hsmall x hx) (hsmall y hy) (by linarith) (by linarith) hN
    ?_ rfl ?_
  · intro t
    obtain ⟨q', hq'⟩ := exists_rot (qp N) t
    have h1 := hR (qp N) q' hqN (hpK N) (hre N) t hq' x hx y hy
    have h2 := hR (qp N) q' hqN (hpK N) (hre N) (t + 2 * π / N) (fun z => by
      rw [hq', hval, hval, add_comm t, ← rotFun_add, EN_rot_period hax hN]) x hx y hy
    push_cast at h2
    exact h2.trans h1.symm
  · refine hR (qp N) (qm N) hqN (hpK N) (hre N) (π / N) (fun z => ?_) x hx y hy
    rw [hneg, hval, EN_rot_half hax hN]
    show -(qp N z) = _
    rw [hval]; push_cast; simp

end PaperVerify.IM8

#print axioms PaperVerify.IM8.th_lower_cond
