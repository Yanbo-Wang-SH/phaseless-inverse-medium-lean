import PaperVerify.IM8Fredholm

/-!
# Conditional version of lem:analytic (abstract data)

Combines the parts of `IM8Fredholm.lean` into the four conclusions of lem:analytic (holomorphy, uniform
boundedness, continuity in `q`, reciprocity), stated for abstract data: `X` (`L²(D)` in the paper), a symmetric
bilinear pairing `B`, a compact `B`-symmetric `V`, a continuous `B`-symmetric `Q` on a compact parameter
space `P` (`𝒦` in the paper, with the `C⁰` topology), and a bounded holomorphic `X`-valued function `φ` of the
endpoint (`y ↦ Φ(·,y)|_D` in the paper, defined on `ℰ_η`).

Explicit hypothesis `hinj`: `V (Q q v) = v ⇒ v = 0` (the paper uses Rellich's lemma and a Fourier argument).
`W q x y := B (φ x) (Q q ((1 − V Q q)^{-1} (φ y)))` is the right-hand side of (eq:vol).
-/

open Topology

namespace PaperVerify.IM8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **lem:analytic (conditional version, abstract data)**. -/
theorem lem_analytic_cond {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : X →L[ℂ] X →L[ℂ] ℂ) (hB : ∀ a b, B a b = B b a)
    {V : X →L[ℂ] X} (hV : IsCompactOperator V) (hVs : ∀ a b, B (V a) b = B a (V b))
    (Q : P → X →L[ℂ] X) (hQ : Continuous Q) (hQs : ∀ q a b, B (Q q a) b = B a (Q q b))
    (hinj : ∀ q v, V (Q q v) = v → v = 0)
    {U : Set E} {φ : E → X} (hφ : DifferentiableOn ℂ φ U) {Mφ : ℝ}
    (hMφ : ∀ x ∈ U, ‖φ x‖ ≤ Mφ) :
    ∃ Λ0 : ℝ,
      (∀ q, DifferentiableOn ℂ
        (fun p : E × E => B (φ p.1) (Q q (Ring.inverse (1 - V * Q q) (φ p.2)))) (U ×ˢ U)) ∧
      (∀ q, ∀ x ∈ U, ∀ y ∈ U,
        ‖B (φ x) (Q q (Ring.inverse (1 - V * Q q) (φ y)))‖ ≤ Λ0) ∧
      (∀ q x y, B (φ x) (Q q (Ring.inverse (1 - V * Q q) (φ y))) =
        B (φ y) (Q q (Ring.inverse (1 - V * Q q) (φ x)))) ∧
      (∀ q0, ∀ ε > 0, ∀ᶠ q in 𝓝 q0, ∀ x ∈ U, ∀ y ∈ U,
        ‖B (φ x) (Q q (Ring.inverse (1 - V * Q q) (φ y))) -
          B (φ x) (Q q0 (Ring.inverse (1 - V * Q q0) (φ y)))‖ ≤ ε) := by
  obtain ⟨hu, hS, Λ, hΛ⟩ := analytic_abstract B hV Q hQ hinj
  refine ⟨|Λ| * Mφ * Mφ, ?_, ?_, ?_, ?_⟩
  · intro q
    exact pairing_differentiableOn B (Q q * Ring.inverse (1 - V * Q q)) hφ hφ
  · intro q x hx y hy
    have h := hΛ q (φ y) (φ x)
    have hx' := hMφ x hx
    have hy' := hMφ y hy
    have hM0 : 0 ≤ Mφ := (norm_nonneg _).trans hx'
    calc _ ≤ Λ * ‖φ y‖ * ‖φ x‖ := h
      _ ≤ |Λ| * ‖φ y‖ * ‖φ x‖ := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self Λ) (norm_nonneg (φ y))) (norm_nonneg (φ x))
          exact this
      _ ≤ |Λ| * Mφ * Mφ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy' (abs_nonneg _)) hx' (norm_nonneg _)
            (mul_nonneg (abs_nonneg _) hM0)
  · intro q x y
    exact pairing_symm B hB V (Q q) hVs (hQs q) (hu q) (φ y) (φ x)
  · intro q0 ε hε
    have hδ : 0 < ε / (‖B‖ * |Mφ| * |Mφ| + 1) := by
      have : 0 ≤ ‖B‖ * |Mφ| * |Mφ| :=
        mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg B) (abs_nonneg _))
          (abs_nonneg _)
      positivity
    have hev := (hS.tendsto q0).eventually (Metric.ball_mem_nhds _ hδ)
    filter_upwards [hev] with q hq x hx y hy
    rw [dist_eq_norm] at hq
    have hx' := (hMφ x hx).trans (le_abs_self Mφ)
    have hy' := (hMφ y hy).trans (le_abs_self Mφ)
    have e : B (φ x) (Q q (Ring.inverse (1 - V * Q q) (φ y))) -
        B (φ x) (Q q0 (Ring.inverse (1 - V * Q q0) (φ y))) =
        B (φ x) ((Q q * Ring.inverse (1 - V * Q q) -
          Q q0 * Ring.inverse (1 - V * Q q0)) (φ y)) := by
      rw [ContinuousLinearMap.sub_apply, map_sub]; rfl
    rw [e]
    have hB0 := ContinuousLinearMap.opNorm_nonneg B
    have h1 := B.le_opNorm₂ (φ x) ((Q q * Ring.inverse (1 - V * Q q) -
      Q q0 * Ring.inverse (1 - V * Q q0)) (φ y))
    have h2 := (Q q * Ring.inverse (1 - V * Q q) -
      Q q0 * Ring.inverse (1 - V * Q q0)).le_opNorm (φ y)
    have hD0 := ContinuousLinearMap.opNorm_nonneg (Q q * Ring.inverse (1 - V * Q q) -
      Q q0 * Ring.inverse (1 - V * Q q0))
    have h3 : ‖(Q q * Ring.inverse (1 - V * Q q) -
        Q q0 * Ring.inverse (1 - V * Q q0)) (φ y)‖ ≤
        ε / (‖B‖ * |Mφ| * |Mφ| + 1) * |Mφ| :=
      h2.trans (mul_le_mul hq.le hy' (norm_nonneg _) hδ.le)
    have h4 : ‖B‖ * ‖φ x‖ * ‖(Q q * Ring.inverse (1 - V * Q q) -
        Q q0 * Ring.inverse (1 - V * Q q0)) (φ y)‖ ≤
        ‖B‖ * |Mφ| * (ε / (‖B‖ * |Mφ| * |Mφ| + 1) * |Mφ|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx' hB0) h3 (norm_nonneg _)
        (mul_nonneg hB0 (abs_nonneg _))
    have h5 : ‖B‖ * |Mφ| * (ε / (‖B‖ * |Mφ| * |Mφ| + 1) * |Mφ|) ≤ ε := by
      have hK : 0 ≤ ‖B‖ * |Mφ| * |Mφ| :=
        mul_nonneg (mul_nonneg hB0 (abs_nonneg _)) (abs_nonneg _)
      have e2 : ‖B‖ * |Mφ| * (ε / (‖B‖ * |Mφ| * |Mφ| + 1) * |Mφ|) =
          ε * ((‖B‖ * |Mφ| * |Mφ|) / (‖B‖ * |Mφ| * |Mφ| + 1)) := by
        field_simp
      rw [e2]
      have : (‖B‖ * |Mφ| * |Mφ|) / (‖B‖ * |Mφ| * |Mφ| + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      nlinarith
    linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.lem_analytic_cond
