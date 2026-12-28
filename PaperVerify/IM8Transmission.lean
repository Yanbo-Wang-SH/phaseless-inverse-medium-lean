import Mathlib
import PaperVerify.IM8Resolvent

/-!
# Algebraic identities for the transmission into the inner ball

* `outgoing_factor`: `U = (I−VK)⁻¹H`, `Z = (I−iΩHᵗKU)⁻¹` ⇒ `(I−(V+iHΩHᵗ)K)(UZ) = H`,
  which is `(I−GK)⁻¹H = UZ` in the paper (only the right inverse property of `Z` is needed here).
* `T_increment`: `T(K+f) − T(K) = (I−KG)⁻¹ f (I−G(K+f))⁻¹` (exact identity).
* `T_hasFDerivAt`: in a Banach algebra the derivative of `K ↦ K(I−GK)⁻¹` is `f ↦ (I−KG)⁻¹ f (I−GK)⁻¹`,
  the operator form of `dTₙ(K)[f] = Zᵗ Uᵗ f U Z` in the paper.
* `re_trace_pairing`: `C = Z C₀ Zᵗ`, `X` a real matrix ⇒ `Re tr(C₀ Zᵗ X Z) = tr((Re C) X)`,
  that is, `c·dF[f] = tr(Uᵗ f U A)`.
* `split_tail`: `(I−VK_b)U = U^in`, `(I−VK_b)U_b = H_b`, `U^tail = U^in − H_b S` and `I−VK_b` injective ⇒
  `U = U_b S + (I−VK_b)⁻¹ U^tail` (with `W` standing for `(I−VK_b)⁻¹U^tail`).
-/

namespace PaperVerify.IM8

section Lin
variable {S E F : Type*} [CommRing S] [AddCommGroup E] [Module S E] [AddCommGroup F] [Module S F]

theorem outgoing_factor (V K : E →ₗ[S] E) (H U : F →ₗ[S] E) (Ht : E →ₗ[S] F) (Ω Z : F →ₗ[S] F)
    (c : S) (hU : ∀ y, U y - V (K (U y)) = H y)
    (hZ : ∀ y, Z y - c • Ω (Ht (K (U (Z y)))) = y) (y : F) :
    U (Z y) - (V (K (U (Z y))) + c • H (Ω (Ht (K (U (Z y)))))) = H y := by
  have h1 := hU (Z y)
  calc U (Z y) - (V (K (U (Z y))) + c • H (Ω (Ht (K (U (Z y))))))
      = (U (Z y) - V (K (U (Z y)))) - c • H (Ω (Ht (K (U (Z y))))) := by abel
    _ = H (Z y - c • Ω (Ht (K (U (Z y))))) := by rw [h1, map_sub, map_smul]
    _ = H y := by rw [hZ]

theorem split_tail (A : E →ₗ[S] E) (hA : Function.Injective A) (U Ub : F →ₗ[S] E)
    (Uin Hb Utail W : F →ₗ[S] E) (Sm : F →ₗ[S] F) (hU : A ∘ₗ U = Uin) (hUb : A ∘ₗ Ub = Hb)
    (htail : Utail = Uin - Hb ∘ₗ Sm) (hW : A ∘ₗ W = Utail) :
    U = Ub ∘ₗ Sm + W := by
  ext y
  apply hA
  have e1 := LinearMap.congr_fun hU y
  have e2 := LinearMap.congr_fun hUb (Sm y)
  have e3 := LinearMap.congr_fun hW y
  have e4 := LinearMap.congr_fun htail y
  simp only [LinearMap.comp_apply, LinearMap.sub_apply] at e1 e2 e3 e4
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [e1, e2, e3, e4]
  abel

end Lin

section Ring
variable {R : Type*} [Ring R]

theorem T_increment (K f G : R) (u w : Rˣ) (hu : (u : R) = 1 - K * G)
    (hw : (w : R) = 1 - G * (K + f)) :
    (K + f) * ↑w⁻¹ - ↑u⁻¹ * K = ↑u⁻¹ * f * ↑w⁻¹ := by
  have lhs : (K + f) * ↑w⁻¹ - ↑u⁻¹ * K = ↑u⁻¹ * ((u : R) * (K + f) - K * (w : R)) * ↑w⁻¹ := by
    rw [mul_sub, sub_mul]
    congr 1
    · simp only [← mul_assoc, Units.inv_mul, one_mul]
    · simp only [mul_assoc, Units.mul_inv, mul_one]
  rw [lhs, hu, hw]
  congr 2
  noncomm_ring

end Ring

section Deriv
variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedRing R] [HasSummableGeomSeries R]
  [NormedAlgebra 𝕜 R]

open ContinuousLinearMap in
theorem T_hasFDerivAt (G K : R) (u v : Rˣ) (hu : (u : R) = 1 - K * G) (hv : (v : R) = 1 - G * K) :
    ∃ D : R →L[𝕜] R, HasFDerivAt (fun K' => K' * Ring.inverse (1 - G * K')) D K ∧
      ∀ f, D f = ↑u⁻¹ * f * ↑v⁻¹ := by
  have h1 : HasFDerivAt (fun K' : R => 1 - G * K') (-(ContinuousLinearMap.mul 𝕜 R G)) K := by
    exact ((ContinuousLinearMap.mul 𝕜 R G).hasFDerivAt).const_sub 1
  have h0 := hasFDerivAt_ringInverse (𝕜 := 𝕜) v
  rw [hv] at h0
  have h2 := h0.comp K h1
  have h3 := (hasFDerivAt_id (𝕜 := 𝕜) K).mul' h2
  refine ⟨_, h3, fun f => ?_⟩
  have hinv : Ring.inverse (1 - G * K) = (↑v⁻¹ : R) := by rw [← hv, Ring.inverse_unit]
  have hp := push_through K G u v hu hv
  have hua : (↑u⁻¹ : R) * (1 - K * G) = 1 := by rw [← hu, Units.inv_mul]
  have key : K * ((↑v⁻¹ : R) * (G * f) * ↑v⁻¹) + f * ↑v⁻¹ = ↑u⁻¹ * f * ↑v⁻¹ := by
    have e1 : K * ((↑v⁻¹ : R) * (G * f) * ↑v⁻¹) = ↑u⁻¹ * K * G * f * ↑v⁻¹ := by
      rw [← mul_assoc, ← mul_assoc, hp]; simp only [mul_assoc]
    have e2 : f * (↑v⁻¹ : R) = ↑u⁻¹ * (1 - K * G) * f * ↑v⁻¹ := by rw [hua, one_mul]
    rw [e1, e2]; noncomm_ring
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, mulLeftRight_apply, ContinuousLinearMap.mul_apply',
    Function.comp_apply, id_eq, hinv] at *
  first
    | exact key
    | (rw [← key]; simp [mul_assoc])
    | (rw [← key]; noncomm_ring)
    | (simp [hinv, mul_assoc] at key ⊢; rw [← key]; noncomm_ring)

end Deriv

section Trace
open Matrix
variable {k r : Type*} [Fintype k] [Fintype r]

theorem re_trace_pairing (C0 : Matrix k k ℂ) (Z : Matrix r k ℂ) (X : Matrix r r ℝ) :
    (trace (C0 * (Zᵀ * X.map (fun x : ℝ => (x : ℂ)) * Z))).re =
      trace ((Z * C0 * Zᵀ).map Complex.re * X) := by
  set Xc : Matrix r r ℂ := X.map (fun x : ℝ => (x : ℂ)) with hXc
  have hc : trace (C0 * (Zᵀ * Xc * Z)) = trace ((Z * C0 * Zᵀ) * Xc) := by
    calc trace (C0 * (Zᵀ * Xc * Z)) = trace ((Zᵀ * Xc * Z) * C0) := trace_mul_comm _ _
      _ = trace (Zᵀ * (Xc * Z * C0)) := by simp only [Matrix.mul_assoc]
      _ = trace ((Xc * Z * C0) * Zᵀ) := trace_mul_comm _ _
      _ = trace (Xc * (Z * C0 * Zᵀ)) := by simp only [Matrix.mul_assoc]
      _ = trace ((Z * C0 * Zᵀ) * Xc) := trace_mul_comm _ _
  rw [hc, hXc]
  simp only [trace, diag, Matrix.mul_apply, map_apply, Complex.re_sum, Complex.re_mul_ofReal]

end Trace

end PaperVerify.IM8

#print axioms PaperVerify.IM8.outgoing_factor
#print axioms PaperVerify.IM8.split_tail
#print axioms PaperVerify.IM8.T_increment
#print axioms PaperVerify.IM8.T_hasFDerivAt
#print axioms PaperVerify.IM8.re_trace_pairing
