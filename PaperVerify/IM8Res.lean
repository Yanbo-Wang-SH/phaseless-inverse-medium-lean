import Mathlib

/-!
# (eq:res) in lem:pair

In the proof of lem:pair, `A_j = (I − VQ_j)^{-1}`, `𝓑_j = Q_j A_j`, and `V`, `Q_j` are symmetric for the bilinear
pairing. Then `𝓑₁ − 𝓑₂ = A₁^{tr} P A₂` (`P = Q₁ − Q₂`), hence
`(W₁ − W₂)(x,y) = [φ_x, (𝓑₁ − 𝓑₂)φ_y] = [A₁φ_x, P A₂ φ_y]` ((eq:res)).

Here the paired form is proved directly, without transposed operators:
`B φ ((Q₁A₁ − Q₂A₂) ψ) = B (A₁ φ) ((Q₁ − Q₂)(A₂ ψ))`.
Only the symmetry of `V`, `Q₁` and the existence of the two inverses are used.
-/

namespace PaperVerify.IM8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

lemma inverse_apply_eq {V Q : X →L[ℂ] X} (hu : IsUnit (1 - V * Q)) (f : X) :
    Ring.inverse (1 - V * Q) f - V (Q (Ring.inverse (1 - V * Q) f)) = f := by
  have := congrArg (fun S : X →L[ℂ] X => S f) (Ring.mul_inverse_cancel _ hu)
  simpa using this

/-- **(eq:res)**. -/
theorem res_identity (B : X →L[ℂ] X →L[ℂ] ℂ) {V Q1 Q2 : X →L[ℂ] X}
    (hV : ∀ a b, B (V a) b = B a (V b)) (hQ1 : ∀ a b, B (Q1 a) b = B a (Q1 b))
    (hu1 : IsUnit (1 - V * Q1)) (hu2 : IsUnit (1 - V * Q2)) (φ ψ : X) :
    B φ (Q1 (Ring.inverse (1 - V * Q1) ψ) - Q2 (Ring.inverse (1 - V * Q2) ψ)) =
      B (Ring.inverse (1 - V * Q1) φ)
        (Q1 (Ring.inverse (1 - V * Q2) ψ) - Q2 (Ring.inverse (1 - V * Q2) ψ)) := by
  set u := Ring.inverse (1 - V * Q1) φ with hu
  set u' := Ring.inverse (1 - V * Q1) ψ with hu'
  set v := Ring.inverse (1 - V * Q2) ψ with hv
  have eu : u - V (Q1 u) = φ := inverse_apply_eq hu1 φ
  have eu' : u' - V (Q1 u') = ψ := inverse_apply_eq hu1 ψ
  have ev : v - V (Q2 v) = ψ := inverse_apply_eq hu2 ψ
  -- B(φ, Q₁u') = B(u, Q₁ψ)
  have h1 : B φ (Q1 u') = B u (Q1 ψ) := by
    rw [← eu, ← eu']
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    rw [hV (Q1 u) (Q1 u'), hQ1 u (V (Q1 u'))]
  -- B(φ, Q₂v) = B(u, Q₂v) − B(u, Q₁VQ₂v)
  have h2 : B φ (Q2 v) = B u (Q2 v) - B u (Q1 (V (Q2 v))) := by
    rw [← eu]
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    rw [hV (Q1 u) (Q2 v), hQ1 u (V (Q2 v))]
  -- B(u, Q₁ψ) = B(u, Q₁v) − B(u, Q₁VQ₂v)
  have h3 : B u (Q1 ψ) = B u (Q1 v) - B u (Q1 (V (Q2 v))) := by
    rw [← ev]
    simp only [map_sub]
  rw [map_sub, h1, h2, h3, map_sub]
  abel

end PaperVerify.IM8

#print axioms PaperVerify.IM8.res_identity
