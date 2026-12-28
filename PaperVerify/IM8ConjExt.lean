import Mathlib

/-!
# (eq:ab): holomorphic extension of the real and imaginary parts

In the paper, the extensions of the real and imaginary parts of `W` are `(W+W^#)/2` and `(W−W^#)/(2i)`, with
`W^#(x,y) = conj W(x̄, ȳ)`. Proved here on `ℂⁿ`:
* `hasFDerivAt_sharp`: `f` complex differentiable at `z` ⇒ `f^#(w) = conj f(w̄)` complex differentiable at `z̄`;
* `sharp_real`: at real points `(f + f^#)/2 = Re f`, `(f − f^#)/(2i) = Im f`.
-/

open ComplexConjugate

namespace PaperVerify.IM8

variable {n : Type*} [Fintype n]

/-- Componentwise conjugation. -/
def cj (w : n → ℂ) : n → ℂ := fun i => conj (w i)

theorem cj_add (a b : n → ℂ) : cj (a + b) = cj a + cj b := by funext i; simp [cj]
theorem cj_smul (c : ℂ) (a : n → ℂ) : cj (c • a) = conj c • cj a := by funext i; simp [cj]
theorem cj_rsmul (c : ℝ) (a : n → ℂ) : cj (c • a) = c • cj a := by
  funext i; simp [cj, Complex.real_smul]
theorem continuous_cj : Continuous (cj : (n → ℂ) → (n → ℂ)) :=
  continuous_pi fun i => Complex.continuous_conj.comp (continuous_apply i)

/-- Componentwise conjugation as a real-linear continuous map. -/
noncomputable def cjCLM : (n → ℂ) →L[ℝ] (n → ℂ) :=
  ⟨{ toFun := cj, map_add' := cj_add, map_smul' := cj_rsmul }, continuous_cj⟩

theorem cjCLM_apply (w : n → ℂ) : cjCLM w = cj w := rfl

theorem hasFDerivAt_sharp {f : (n → ℂ) → ℂ} {L : (n → ℂ) →L[ℂ] ℂ} {z : n → ℂ}
    (hf : HasFDerivAt f L z) :
    ∃ L' : (n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun w => conj (f (cj w))) L' (cj z) := by
  -- the complex-linear L'(w) = conj (L (cj w))
  let L'l : (n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => conj (L (cj w))
      map_add' := fun a b => by
        show conj (L (cj (a + b))) = conj (L (cj a)) + conj (L (cj b))
        rw [cj_add, map_add, map_add]
      map_smul' := fun c a => by
        show conj (L (cj (c • a))) = c • conj (L (cj a))
        rw [cj_smul, map_smul, smul_eq_mul, map_mul, Complex.conj_conj, smul_eq_mul] }
  have hcont : Continuous L'l := by
    show Continuous fun w => conj (L (cj w))
    exact Complex.continuous_conj.comp (L.continuous.comp continuous_cj)
  let L' : (n → ℂ) →L[ℂ] ℂ := ⟨L'l, hcont⟩
  refine ⟨L', ?_⟩
  -- real differentiability
  have hcz : cj (cj z) = z := by funext i; simp [cj]
  have h1 : HasFDerivAt (fun w : n → ℂ => cj w) (cjCLM (n := n)) (cj z) := cjCLM.hasFDerivAt
  have h2 : HasFDerivAt f (L.restrictScalars ℝ) (cj (cj z)) := by
    rw [hcz]; exact hf.restrictScalars ℝ
  have h3 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp (cj z) (h2.comp (cj z) h1)
  refine hasFDerivAt_of_restrictScalars ℝ h3 ?_
  ext w
  simp [L', L'l, cjCLM_apply]

theorem sharp_real (W : ℂ) :
    (W + conj W) / 2 = (W.re : ℂ) ∧ (W - conj W) / (2 * Complex.I) = (W.im : ℂ) := by
  constructor
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.hasFDerivAt_sharp
#print axioms PaperVerify.IM8.sharp_real
