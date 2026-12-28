import PaperVerify.IM8Rotation
import PaperVerify.IM8TubeStrip
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Assembly of lem:rotation (conditional version)

* `Orot α`: complex rotation about the `x₃` axis (`α` complex); `Orot_add` (group law, also for complex `α`),
  `Orot_periodic`, `Orot_dev`: `‖O_α x − O_{Re α}x‖ ≤ 2‖x‖(e^{|Im α|} − 1)`
  (in the paper, `|O_{u+iv}x − O_ux| ≤ C|v|`);
* `strip_identity`: holomorphic on a strip and zero on the real axis ⇒ zero on the strip (identity theorem);
* **`lem_rotation_cond`**: suppose that the kernel `F = W_{q_N^+}`, as a function of the two endpoints, is
  holomorphic and `≤ Λ₀` in the `d`-tube of the set of endpoints `{(O_t x, O_t y) : t ∈ ℝ}` (lem:analytic), and
  that for real `t`, `F(O_{t+2π/N}x, O_{t+2π/N}y) = F(O_tx, O_ty)` and
  `F(O_{π/N}x, O_{π/N}y) = W_{q_N^-}(x,y)` (from (eq:rot) and (eq:examples)). Then
  `|W_{q_N^+}(x,y) − W_{q_N^-}(x,y)| ≤ (4Λ₀/(1−e^{−2b})) e^{−bN}`,
  where `b` depends only on `d` and `‖x‖, ‖y‖` (not on `N`); this is (eq:lo2) of the paper.
-/

open Complex Metric Filter Topology
open scoped Real

namespace PaperVerify.IM8

noncomputable def Orot (α : ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![Complex.cos α * x 0 - Complex.sin α * x 1, Complex.sin α * x 0 + Complex.cos α * x 1, x 2]

theorem Orot_zero (x : Fin 3 → ℂ) : Orot 0 x = x := by
  funext i; fin_cases i <;> simp [Orot]

theorem Orot_add (α β : ℂ) (x : Fin 3 → ℂ) : Orot (α + β) x = Orot α (Orot β x) := by
  funext i; fin_cases i <;> simp [Orot, Complex.cos_add, Complex.sin_add] <;> ring

theorem Orot_periodic (α : ℂ) (x : Fin 3 → ℂ) : Orot (α + 2 * π) x = Orot α x := by
  funext i; fin_cases i <;> simp [Orot, Complex.cos_add_two_pi, Complex.sin_add_two_pi]

theorem Orot_differentiable (x : Fin 3 → ℂ) : Differentiable ℂ (fun α => Orot α x) := by
  intro α
  rw [differentiableAt_pi]
  intro i; fin_cases i <;> simp [Orot] <;> fun_prop

theorem Orot_dev (x : Fin 3 → ℝ) (α : ℂ) :
    ‖Orot α (fun i => (x i : ℂ)) - Orot (α.re : ℂ) (fun i => (x i : ℂ))‖ ≤
      2 * ‖x‖ * (Real.exp |α.im| - 1) := by
  set E := Real.exp |α.im| - 1
  have hE : 0 ≤ E := by have := Real.add_one_le_exp |α.im|; linarith [abs_nonneg α.im]
  have hc := cos_dev α; have hs := sin_dev α
  have hx : ∀ i, ‖(x i : ℂ)‖ ≤ ‖x‖ := fun i => by
    rw [Complex.norm_real]; exact norm_le_pi_norm x i
  have key : ∀ (a b : ℂ) (i j : Fin 3), ‖a‖ ≤ E → ‖b‖ ≤ E →
      ‖a * (x i : ℂ) + b * (x j : ℂ)‖ ≤ 2 * ‖x‖ * E := by
    intro a b i j ha hb
    calc ‖a * (x i : ℂ) + b * (x j : ℂ)‖ ≤ ‖a‖ * ‖(x i : ℂ)‖ + ‖b‖ * ‖(x j : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ E * ‖x‖ + E * ‖x‖ := by
          gcongr
          · exact hx i
          · exact hx j
      _ = 2 * ‖x‖ * E := by ring
  have hpos : 0 ≤ 2 * ‖x‖ * E := by positivity
  set xc : Fin 3 → ℂ := fun i => (x i : ℂ)
  have e0 : (Orot α xc - Orot (α.re : ℂ) xc) 0 = (Complex.cos α - Complex.cos α.re) * (x 0 : ℂ)
      + (-(Complex.sin α - Complex.sin α.re)) * (x 1 : ℂ) := by simp [Orot, xc]; ring
  have e1 : (Orot α xc - Orot (α.re : ℂ) xc) 1 = (Complex.sin α - Complex.sin α.re) * (x 0 : ℂ)
      + (Complex.cos α - Complex.cos α.re) * (x 1 : ℂ) := by simp [Orot, xc]; ring
  have e2 : (Orot α xc - Orot (α.re : ℂ) xc) 2 = 0 := by simp [Orot, xc]
  refine (pi_norm_le_iff_of_nonneg hpos).mpr fun i => ?_
  fin_cases i
  · show ‖(Orot α xc - Orot (α.re : ℂ) xc) 0‖ ≤ _
    rw [e0]; exact key _ _ 0 1 hc (by rw [norm_neg]; exact hs)
  · show ‖(Orot α xc - Orot (α.re : ℂ) xc) 1‖ ≤ _
    rw [e1]; exact key _ _ 0 1 hs hc
  · show ‖(Orot α xc - Orot (α.re : ℂ) xc) 2‖ ≤ _
    rw [e2, norm_zero]; exact hpos

theorem hstrip_eq (b : ℝ) : hstrip b = Complex.im ⁻¹' Set.Ioo (-b) b := by
  ext z; simp [hstrip, abs_lt]

theorem hstrip_open (b : ℝ) : IsOpen (hstrip b) := by
  rw [hstrip_eq]; exact isOpen_Ioo.preimage continuous_im

theorem hstrip_preconnected (b : ℝ) : IsPreconnected (hstrip b) := by
  rw [hstrip_eq]
  exact ((convex_Ioo (-b) b).linear_preimage Complex.imLm).isPreconnected

theorem strip_identity {G : ℂ → ℂ} {b : ℝ} (hb : 0 < b) (hG : DifferentiableOn ℂ G (hstrip b))
    (hreal : ∀ t : ℝ, G t = 0) : ∀ z ∈ hstrip b, G z = 0 := by
  have han : AnalyticOnNhd ℂ G (hstrip b) :=
    (analyticOnNhd_iff_differentiableOn (hstrip_open b)).mpr hG
  have h0 : (0 : ℂ) ∈ hstrip b := by simpa using ofReal_mem_hstrip hb 0
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G z = 0 := by
    have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rw [ofReal_zero] at this; exact this
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall fun n => hreal _)
  intro z hz
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero (hstrip_preconnected b) h0 hfreq hz

/-- **lem:rotation (conditional version)**. -/
theorem lem_rotation_cond (x y : Fin 3 → ℝ) {F : (Fin 3 → ℂ) × (Fin 3 → ℂ) → ℂ} {d Λ₀ δ b : ℝ}
    (hF : ∀ z w, (∃ t : ℝ, ‖z - Orot t (fun i => (x i : ℂ))‖ < d ∧
        ‖w - Orot t (fun i => (y i : ℂ))‖ < d) →
      DifferentiableAt ℂ F (z, w) ∧ ‖F (z, w)‖ ≤ Λ₀)
    (hδx : 2 * ‖x‖ * (Real.exp δ - 1) < d) (hδy : 2 * ‖y‖ * (Real.exp δ - 1) < d)
    (hb : 0 < b) (hbδ : b < δ) {N : ℕ} (hN : 1 ≤ N)
    (hsym : ∀ t : ℝ, F (Orot (t + 2 * π / N) (fun i => (x i : ℂ)),
        Orot (t + 2 * π / N) (fun i => (y i : ℂ))) =
      F (Orot t (fun i => (x i : ℂ)), Orot t (fun i => (y i : ℂ))))
    {Wp Wm : ℂ} (hp : F ((fun i => (x i : ℂ)), (fun i => (y i : ℂ))) = Wp)
    (hm : F (Orot ((π / N : ℝ) : ℂ) (fun i => (x i : ℂ)),
        Orot ((π / N : ℝ) : ℂ) (fun i => (y i : ℂ))) = Wm) :
    ‖Wp - Wm‖ ≤ 4 * Λ₀ / (1 - Real.exp (-(2 * b))) * Real.exp (-(b * N)) := by
  set xc : Fin 3 → ℂ := fun i => (x i : ℂ)
  set yc : Fin 3 → ℂ := fun i => (y i : ℂ)
  obtain ⟨Fo, hFo⟩ : ∃ Fo : ℂ → ℂ, Fo = fun α => F (Orot α xc, Orot α yc) := ⟨_, rfl⟩
  have hloc : ∀ α ∈ hstrip δ, DifferentiableAt ℂ Fo α ∧ ‖Fo α‖ ≤ Λ₀ := by
    intro α hα
    have hα' : |α.im| ≤ δ := le_of_lt hα
    have hEδ : Real.exp |α.im| - 1 ≤ Real.exp δ - 1 := by linarith [Real.exp_le_exp.mpr hα']
    have hin : ∃ t : ℝ, ‖Orot α xc - Orot t xc‖ < d ∧ ‖Orot α yc - Orot t yc‖ < d := by
      refine ⟨α.re, ?_, ?_⟩
      · exact lt_of_le_of_lt ((Orot_dev x α).trans
          (mul_le_mul_of_nonneg_left hEδ (by positivity))) hδx
      · exact lt_of_le_of_lt ((Orot_dev y α).trans
          (mul_le_mul_of_nonneg_left hEδ (by positivity))) hδy
    obtain ⟨hd, hbd⟩ := hF _ _ hin
    rw [hFo]
    exact ⟨hd.comp α ((Orot_differentiable xc α).prodMk (Orot_differentiable yc α)), hbd⟩
  have hshift : ∀ (c : ℝ) (α : ℂ), α ∈ hstrip δ → α + c ∈ hstrip δ :=
    fun c α hα => add_real_mem_hstrip hα c
  have hδ0 : 0 < δ := hb.trans hbδ
  -- extend the symmetry to the strip
  have hsym' : ∀ α ∈ hstrip δ, Fo (α + ((2 * π / N : ℝ) : ℂ)) = Fo α := by
    have hG : DifferentiableOn ℂ (fun α => Fo (α + ((2 * π / N : ℝ) : ℂ)) - Fo α) (hstrip δ) := by
      intro α hα
      have h1 := (hloc _ (hshift (2 * π / N) α hα)).1
      exact ((h1.comp α (differentiableAt_id.add_const _)).sub (hloc α hα).1).differentiableWithinAt
    have := strip_identity hδ0 hG (fun t => by
      show Fo ((t : ℂ) + ((2 * π / N : ℝ) : ℂ)) - Fo t = 0
      rw [hFo, sub_eq_zero]; beta_reduce
      exact_mod_cast hsym t)
    intro α hα; exact sub_eq_zero.mp (this α hα)
  obtain ⟨D, hD⟩ : ∃ D : ℂ → ℂ, D = fun α => Fo α - Fo (α + ((π / N : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hDd : DifferentiableOn ℂ D (hstrip δ) := by
    rw [hD]; intro α hα
    have h1 := (hloc _ (hshift (π / N) α hα)).1
    exact ((hloc α hα).1.sub (h1.comp α (differentiableAt_id.add_const _))).differentiableWithinAt
  have hDb : ∀ z ∈ hstrip δ, ‖D z‖ ≤ 2 * Λ₀ := by
    intro z hz
    rw [hD]; beta_reduce
    calc ‖Fo z - Fo (z + ((π / N : ℝ) : ℂ))‖ ≤ ‖Fo z‖ + ‖Fo (z + ((π / N : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
      _ ≤ Λ₀ + Λ₀ := add_le_add (hloc z hz).2 (hloc _ (hshift (π / N) z hz)).2
      _ = 2 * Λ₀ := by ring
  have hper : ∀ z ∈ hstrip δ, D (z + 2 * π) = D z := by
    intro z _
    rw [hD, hFo]; beta_reduce
    rw [show z + 2 * π + ((π / N : ℝ) : ℂ) = (z + ((π / N : ℝ) : ℂ)) + 2 * π by ring,
      Orot_periodic, Orot_periodic, Orot_periodic, Orot_periodic]
  have hanti : ∀ z ∈ hstrip δ, D (z + ((π / N : ℝ) : ℂ)) = -D z := by
    intro z hz
    have h2 := hsym' z hz
    have e : z + ((π / N : ℝ) : ℂ) + ((π / N : ℝ) : ℂ) = z + ((2 * π / N : ℝ) : ℂ) := by
      push_cast; ring
    rw [hD]; beta_reduce
    rw [e, h2]; ring
  have hcore := rotation_core hN hb hbδ hDd hDb hper hanti
  have hD0 : D 0 = Wp - Wm := by
    rw [hD]; beta_reduce
    rw [zero_add, hFo]; beta_reduce
    rw [Orot_zero, Orot_zero, hp, hm]
  rw [hD0] at hcore
  calc ‖Wp - Wm‖ ≤ 2 * (2 * Λ₀) / (1 - Real.exp (-(2 * b))) * Real.exp (-(b * N)) := hcore
    _ = 4 * Λ₀ / (1 - Real.exp (-(2 * b))) * Real.exp (-(b * N)) := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Orot_dev
#print axioms PaperVerify.IM8.strip_identity
#print axioms PaperVerify.IM8.lem_rotation_cond
