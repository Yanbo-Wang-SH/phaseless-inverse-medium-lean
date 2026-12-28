import PaperVerify.IM8Sum

/-!
# Assembly of prop:trunc on the torus (conditional version)

In the proof of prop:trunc in the paper, the low frequencies are controlled by (eq:coeff) and lem:sum, the high
frequencies by the `H^s` tail, and absorption gives `‖p‖_{L²} ≤ C e^{C₁T} d + C M T^{−s}`.

The statement here is on the torus (in squared form): a finite set `E ⊂ ℤ³` (the `E_T` of the paper), with
`|ℓ|² ≥ T²` outside `E`;
* `‖p‖²_{H^s} ≤ M_s²`;
* for `ℓ ∈ E`, `‖R_ℓ‖²_{H²} ≤ (C_r/T)²` ((eq:R)) and `|p̂(ℓ) + (pR_ℓ)^(ℓ)| ≤ δ` ((eq:coeff));
* `2 (C_r/T)² Σ_m ⟨m⟩^{−4} ≤ 1/2` (in the paper `T₁` is chosen with `C/T₁ ≤ 1/2`).
Conclusion: `‖p‖²_{L²} ≤ 4 |E| δ² + 2 (T²)^{−s} M_s²`. In the paper `δ` is `C(1+T)⁴e^{2T} d_S` and
`|E_T| ≤ (2T+1)³`; both are absorbed into `C e^{C₁T}`.

The squared form uses `(x+y)² ≤ 2x² + 2y²` in place of Minkowski, which costs a factor 2 in the constant and does not
affect the conclusion.
-/

open MeasureTheory UnitAddTorus

namespace PaperVerify.IM8

noncomputable section

local instance msUAC' : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance haarUAC' : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance probUAC' : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem trunc_torus (E : Finset (Fin 3 → ℤ)) {T s Ms Cr δ : ℝ} (hT : 0 < T) (hs : 0 ≤ s)
    (hE : ∀ ℓ ∉ E, T ^ 2 ≤ ∑ i, (ℓ i : ℝ) ^ 2)
    (p : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))))
    (hHs : Summable (fun m => jap2 m ^ s * ‖mFourierCoeff (⇑p) m‖ ^ 2) ∧
      ∑' m, jap2 m ^ s * ‖mFourierCoeff (⇑p) m‖ ^ 2 ≤ Ms ^ 2)
    (R : (Fin 3 → ℤ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))))
    (hR : ∀ ℓ ∈ (E : Set (Fin 3 → ℤ)),
      Summable (fun m => jap2 m ^ (2 : ℝ) * ‖mFourierCoeff (⇑(R ℓ)) m‖ ^ 2) ∧
      ∑' m, jap2 m ^ (2 : ℝ) * ‖mFourierCoeff (⇑(R ℓ)) m‖ ^ 2 ≤ (Cr / T) ^ 2)
    (hcoef : ∀ ℓ ∈ E, ‖mFourierCoeff (⇑p) ℓ + mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ≤ δ)
    (hsmall : 2 * (Cr / T) ^ 2 * (∑' m : Fin 3 → ℤ, jap2 m ^ (-(2 : ℝ))) ≤ 1 / 2) :
    ∫ t, ‖p t‖ ^ 2 ≤ 4 * E.card * δ ^ 2 + 2 * (T ^ 2) ^ (-s) * Ms ^ 2 := by
  set f : (Fin 3 → ℤ) → ℝ := fun m => ‖mFourierCoeff (⇑p) m‖ ^ 2 with hf
  set N := ∫ t, ‖p t‖ ^ 2 with hN
  have hPars : HasSum f N := hasSum_sq_mFourierCoeff p
  have hN0 : 0 ≤ N := integral_nonneg fun t => sq_nonneg _
  have hsplit : (∑' x : (E : Set (Fin 3 → ℤ)), f x) + ∑' x : ↑((E : Set (Fin 3 → ℤ))ᶜ), f x = N := by
    rw [hPars.summable.tsum_subtype_add_tsum_subtype_compl, hPars.tsum_eq]
  rw [Finset.tsum_subtype' E f] at hsplit
  -- low frequencies
  obtain ⟨-, hsumE⟩ := sum_core (E : Set (Fin 3 → ℤ)) 2 (Cr / T)
    (summable_jap2 (by norm_num : (3 : ℝ) / 2 < 2)) R hR p
  rw [Finset.tsum_subtype' E (fun ℓ => ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ^ 2)] at hsumE
  have hlow : ∑ ℓ ∈ E, f ℓ ≤ 2 * E.card * δ ^ 2 +
      2 * ((Cr / T) ^ 2 * (∑' m : Fin 3 → ℤ, jap2 m ^ (-(2 : ℝ))) * N) := by
    have h1 : ∀ ℓ ∈ E, f ℓ ≤ 2 * δ ^ 2 + 2 * ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ^ 2 := by
      intro ℓ hℓ
      simp only [hf]
      have h2 := norm_sub_le (mFourierCoeff (⇑p) ℓ + mFourierCoeff (fun t => p t * R ℓ t) ℓ)
        (mFourierCoeff (fun t => p t * R ℓ t) ℓ)
      rw [add_sub_cancel_right] at h2
      have h3 := hcoef ℓ hℓ
      have hb0 := norm_nonneg (mFourierCoeff (fun t => p t * R ℓ t) ℓ)
      have ha0 := norm_nonneg (mFourierCoeff (⇑p) ℓ)
      nlinarith [sq_nonneg (δ - ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖)]
    calc ∑ ℓ ∈ E, f ℓ ≤ ∑ ℓ ∈ E, (2 * δ ^ 2 + 2 * ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ^ 2) :=
          Finset.sum_le_sum h1
      _ = 2 * E.card * δ ^ 2 + 2 * ∑ ℓ ∈ E, ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul]; ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hsumE (by norm_num : (0 : ℝ) ≤ 2)
          linarith
  -- high frequencies
  have hT2 : 0 < T ^ 2 := by positivity
  have htail : ∑' x : ↑((E : Set (Fin 3 → ℤ))ᶜ), f x ≤ (T ^ 2) ^ (-s) * Ms ^ 2 := by
    set g : (Fin 3 → ℤ) → ℝ := fun m => jap2 m ^ s * f m with hg
    have hg0 : ∀ m, 0 ≤ g m := fun m => mul_nonneg (Real.rpow_nonneg (jap2_pos m).le _)
      (sq_nonneg _)
    have hgs : Summable g := hHs.1
    have hpt : ∀ x : ↑((E : Set (Fin 3 → ℤ))ᶜ), f x ≤ (T ^ 2) ^ (-s) * g x := by
      rintro ⟨ℓ, hℓ⟩
      have hℓ' : ℓ ∉ E := hℓ
      have hj : T ^ 2 ≤ jap2 ℓ := by
        have := hE ℓ hℓ'; unfold jap2; linarith
      have hpow : (T ^ 2) ^ s ≤ jap2 ℓ ^ s := Real.rpow_le_rpow hT2.le hj hs
      have hone : 1 ≤ (T ^ 2) ^ (-s) * jap2 ℓ ^ s := by
        rw [Real.rpow_neg hT2.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hT2 _),
          one_mul]
        exact hpow
      simp only [hg]
      have hf0 : 0 ≤ f ℓ := sq_nonneg _
      nlinarith
    calc ∑' x : ↑((E : Set (Fin 3 → ℤ))ᶜ), f x
        ≤ ∑' x : ↑((E : Set (Fin 3 → ℤ))ᶜ), (T ^ 2) ^ (-s) * g x :=
          Summable.tsum_le_tsum hpt (hPars.summable.subtype _) ((hgs.subtype _).mul_left _)
      _ = (T ^ 2) ^ (-s) * ∑' x : ↑((E : Set (Fin 3 → ℤ))ᶜ), g x := tsum_mul_left
      _ ≤ (T ^ 2) ^ (-s) * ∑' m, g m :=
          mul_le_mul_of_nonneg_left (hgs.tsum_subtype_le g _ hg0)
            (Real.rpow_nonneg hT2.le _)
      _ ≤ (T ^ 2) ^ (-s) * Ms ^ 2 :=
          mul_le_mul_of_nonneg_left hHs.2 (Real.rpow_nonneg hT2.le _)
  -- absorption
  have habs : 2 * ((Cr / T) ^ 2 * (∑' m : Fin 3 → ℤ, jap2 m ^ (-(2 : ℝ))) * N) ≤ N / 2 := by
    have := mul_le_mul_of_nonneg_right hsmall hN0
    linarith
  linarith

end

end PaperVerify.IM8

#print axioms PaperVerify.IM8.trunc_torus
