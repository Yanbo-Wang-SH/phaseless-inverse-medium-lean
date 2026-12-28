import Mathlib

/-!
# Characterization of the integer-order `H^s` norm by derivatives

`V` is a finite-dimensional real inner product space, `𝓕` is Mathlib's Fourier transform (`e^{−2πi⟨x,ξ⟩}`).
The weight is `1 + ‖2πξ‖²`: with `η = 2πξ`, `hsq s f` is exactly the paper's
`‖f‖²_{H^s} = ∫(1+|η|²)^s|f̂(η)|²dη` (unitary Fourier transform).
* `DN 0 f = ∫‖f‖²`, `DN (s+1) f = DN s f + Σᵢ DN s (∂ᵢf)`;
* **`hsq_eq_DN`**: `f` Schwartz ⇒ `‖f‖²_{H^s} = DN s f` (an equality, with constant 1);
* **`hsq_le_of_deriv`**: `f` vanishes outside a compact set `K` and `‖D^k f‖ ≤ A` (`k ≤ s`) ⇒
  `‖f‖²_{H^s} ≤ (1+d)^s A² |K|`.
-/

open MeasureTheory FourierTransform SchwartzMap LineDeriv
open scoped Real RealInnerProductSpace

namespace PaperVerify.IM8

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

theorem sq_integrable (f : 𝓢(V, ℂ)) : Integrable (fun x => ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
    (f.memLp 2 two_ne_zero volume)

/-- The paper's `‖f‖²_{H^s}`. -/
noncomputable def hsq (s : ℕ) (f : 𝓢(V, ℂ)) : ℝ :=
  ∫ ξ, (1 + ‖(2 * π) • ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2

noncomputable def DN : ℕ → 𝓢(V, ℂ) → ℝ
  | 0, f => ∫ x, ‖f x‖ ^ 2
  | s + 1, f => DN s f + ∑ i, DN s (∂_{stdOrthonormalBasis ℝ V i} f)

theorem fourier_deriv_sq (f : 𝓢(V, ℂ)) (m ξ : V) :
    ‖𝓕 (∂_{m} f) ξ‖ ^ 2 = (2 * π) ^ 2 * ⟪ξ, m⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
  have hg : (inner ℝ · m : V → ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip m).hasTemperateGrowth
  have h : 𝓕 (∂_{m} f) ξ = (2 * π * Complex.I) • ((⟪ξ, m⟫ : ℝ) • 𝓕 f ξ) := by
    rw [fourier_lineDerivOp_eq, SchwartzMap.smul_apply, smulLeftCLM_apply_apply hg]
  rw [h, norm_smul, norm_smul, mul_pow, mul_pow]
  have h1 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [h1, Real.norm_eq_abs, sq_abs]; ring

theorem weight_split_deriv (f : 𝓢(V, ℂ)) (ξ : V) :
    (1 + ‖(2 * π) • ξ‖ ^ 2) * ‖𝓕 f ξ‖ ^ 2 =
      ‖𝓕 f ξ‖ ^ 2 + ∑ i, ‖𝓕 (∂_{stdOrthonormalBasis ℝ V i} f) ξ‖ ^ 2 := by
  simp_rw [fourier_deriv_sq]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h := (stdOrthonormalBasis ℝ V).sum_sq_norm_inner_left ξ
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [h, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

theorem hsq_eq_DN_aux (s : ℕ) : ∀ f : 𝓢(V, ℂ),
    Integrable (fun ξ => (1 + ‖(2 * π) • ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2) ∧ hsq s f = DN s f := by
  induction s with
  | zero =>
    intro f
    refine ⟨?_, ?_⟩
    · simpa using sq_integrable (𝓕 f)
    · simp only [hsq, DN, pow_zero, one_mul]; exact integral_norm_sq_fourier f
  | succ s ih =>
    intro f
    have hfun : (fun ξ => (1 + ‖(2 * π) • ξ‖ ^ 2) ^ (s + 1) * ‖𝓕 f ξ‖ ^ 2) =
        fun ξ => (1 + ‖(2 * π) • ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2 +
          ∑ i, (1 + ‖(2 * π) • ξ‖ ^ 2) ^ s * ‖𝓕 (∂_{stdOrthonormalBasis ℝ V i} f) ξ‖ ^ 2 := by
      funext ξ
      rw [pow_succ, mul_assoc, weight_split_deriv, mul_add, Finset.mul_sum]
    have hs : Integrable (fun ξ => ∑ i, (1 + ‖(2 * π) • ξ‖ ^ 2) ^ s *
        ‖𝓕 (∂_{stdOrthonormalBasis ℝ V i} f) ξ‖ ^ 2) :=
      integrable_finsetSum _ fun i _ => (ih _).1
    refine ⟨by rw [hfun]; exact (ih f).1.add hs, ?_⟩
    unfold hsq
    rw [hfun, integral_add (ih f).1 hs, integral_finsetSum _ fun i _ => (ih _).1]
    simp only [DN]
    rw [← (ih f).2]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (ih _).2

/-- **Characterization by derivatives (equality)**. -/
theorem hsq_eq_DN (s : ℕ) (f : 𝓢(V, ℂ)) : hsq s f = DN s f := (hsq_eq_DN_aux s f).2

theorem deriv_iter_le (f : 𝓢(V, ℂ)) {m : V} (hm : ‖m‖ ≤ 1) (k : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ k (∂_{m} f : 𝓢(V, ℂ)) x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
  set L : (V →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ m
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    rw [one_mul]
    calc ‖T m‖ ≤ ‖T‖ * ‖m‖ := T.le_opNorm m
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
      _ = ‖T‖ := mul_one _
  have he : ((∂_{m} f : 𝓢(V, ℂ)) : V → ℂ) = L ∘ fderiv ℝ f := rfl
  have hd : ContDiff ℝ k (fderiv ℝ f) :=
    (f.smooth (k + 1 : ℕ)).fderiv_right (by exact_mod_cast le_rfl)
  rw [he, ← norm_iteratedFDeriv_fderiv]
  calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ f) x‖ :=
        L.norm_iteratedFDeriv_comp_left hd.contDiffAt le_rfl
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = _ := one_mul _

theorem DN_le {K : Set V} (hK : IsCompact K) {A : ℝ} (hA : 0 ≤ A) (s : ℕ) :
    ∀ f : 𝓢(V, ℂ), (∀ x, x ∉ K → f x = 0) →
      (∀ k ≤ s, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A) →
      DN s f ≤ (1 + (Module.finrank ℝ V : ℝ)) ^ s * (A ^ 2 * volume.real K) := by
  induction s with
  | zero =>
    intro f h0 hd
    have hpt : ∀ x, ‖f x‖ ^ 2 ≤ K.indicator (fun _ => A ^ 2) x := by
      intro x
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        have := hd 0 le_rfl x
        rw [norm_iteratedFDeriv_zero] at this
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      · rw [Set.indicator_of_notMem hx, h0 x hx]; simp
    have hKm : MeasurableSet K := hK.isClosed.measurableSet
    have hi : Integrable (K.indicator (fun _ : V => A ^ 2)) :=
      (integrable_indicator_iff hKm).mpr (integrableOn_const hK.measure_lt_top.ne)
    simp only [DN, pow_zero, one_mul]
    calc ∫ x, ‖f x‖ ^ 2 ≤ ∫ x, K.indicator (fun _ => A ^ 2) x :=
          integral_mono (sq_integrable f) hi hpt
      _ = A ^ 2 * volume.real K := by
          rw [integral_indicator_const _ hKm, smul_eq_mul, mul_comm]
  | succ s ih =>
    intro f h0 hd
    have h1 := ih f h0 fun k hk => hd k (hk.trans (Nat.le_succ s))
    have h2 : ∀ i, DN s (∂_{stdOrthonormalBasis ℝ V i} f) ≤
        (1 + (Module.finrank ℝ V : ℝ)) ^ s * (A ^ 2 * volume.real K) := by
      intro i
      refine ih _ (fun x hx => ?_) (fun k hk x => ?_)
      · have hev : (f : V → ℂ) =ᶠ[nhds x] fun _ => 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using h0 y hy
        rw [lineDerivOp_apply_eq_fderiv, hev.fderiv_eq]; simp
      · exact (deriv_iter_le f ((stdOrthonormalBasis ℝ V).orthonormal.1 i).le k x).trans
          (hd (k + 1) (Nat.succ_le_succ hk) x)
    simp only [DN]
    calc _ ≤ (1 + (Module.finrank ℝ V : ℝ)) ^ s * (A ^ 2 * volume.real K) +
          ∑ _i : Fin (Module.finrank ℝ V),
            (1 + (Module.finrank ℝ V : ℝ)) ^ s * (A ^ 2 * volume.real K) :=
          add_le_add h1 (Finset.sum_le_sum fun i _ => h2 i)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Upper bound for the `H^s` norm from bounds on the derivatives**. -/
theorem hsq_le_of_deriv {K : Set V} (hK : IsCompact K) {A : ℝ} (hA : 0 ≤ A) (s : ℕ) (f : 𝓢(V, ℂ))
    (h0 : ∀ x, x ∉ K → f x = 0) (hd : ∀ k ≤ s, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A) :
    hsq s f ≤ (1 + (Module.finrank ℝ V : ℝ)) ^ s * (A ^ 2 * volume.real K) := by
  rw [hsq_eq_DN]; exact DN_le hK hA s f h0 hd

end PaperVerify.IM8

#print axioms PaperVerify.IM8.hsq_eq_DN
#print axioms PaperVerify.IM8.hsq_le_of_deriv
