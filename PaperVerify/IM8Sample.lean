import PaperVerify.IM8Sum
import PaperVerify.IM8KClosed
import PaperVerify.IM8Defs

/-!
# Sampling inequalities on (rotated, translated) lattices for Fourier transforms of compactly supported functions

`p` is continuous and supported in a fixed compact set `K`, and `𝓕p ∈ L¹`.
* `lat_sum`: `Σ_m (1+|κm − η|²)^{-N} ≤ C`, uniformly in `η` (`N ≥ 2`);
* `point_bound`: `|𝓕p(ξ)|² ≤ C ∫|𝓕p(η)|²(1+|ξ−η|²)^{-N}dη` (`p = pψ`, `ψ = 1` on `K`);
* **`sample_weight`**: `Σ_m (1+|ν_m|²)^s|𝓕p(ν_m)|² ≤ C∫(1+|η|²)^s|𝓕p|²`, `ν_m = O(κm + σ)`, uniformly in the
  isometry `O`;
* **`sample_double`**: `Σ_ℓ Σ_m (1+|ν^{(ℓ)}_m|²)^{-2}|𝓕p(κℓ − ν^{(ℓ)}_m)|² ≤ C∫|𝓕p|²`, where each `ℓ` may have
  its own isometry `O_ℓ`.
  This replaces the argument of the paper, which places all `R_ℓ` on a common torus and applies lem:sum; no
  comparison of `H²` norms between rotated boxes is needed.
-/

open MeasureTheory SchwartzMap Set FourierTransform
open scoped Real ENNReal RealInnerProductSpace ContDiff

namespace PaperVerify.IM8

/-- `1+|ξ|²`. -/
noncomputable def wg (ξ : E3) : ℝ := 1 + ‖ξ‖ ^ 2

theorem wg_ge (ξ : E3) : 1 ≤ wg ξ := by unfold wg; nlinarith [sq_nonneg ‖ξ‖]
theorem wg_pos (ξ : E3) : 0 < wg ξ := one_pos.trans_le (wg_ge ξ)
theorem wg_cont : Continuous wg := by unfold wg; fun_prop
theorem wg_neg (ξ : E3) : wg (-ξ) = wg ξ := by unfold wg; rw [norm_neg]

/-- Peetre. -/
theorem wg_add (x y : E3) : wg (x + y) ≤ 2 * wg x * wg y := by
  unfold wg
  have h := norm_add_le x y
  have h0 := norm_nonneg (x + y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ * ‖y‖), norm_nonneg x, norm_nonneg y,
    pow_le_pow_left₀ h0 h 2]

theorem wg_iso (O : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : wg (O x) = wg x := by unfold wg; rw [O.norm_map]

/-- `(1+|ξ|²)^{-N}`. -/
noncomputable def Jw (N : ℝ) (ξ : E3) : ℝ≥0∞ := ENNReal.ofReal (wg ξ ^ (-N))

theorem Jw_meas (N : ℝ) : Measurable (Jw N) :=
  (wg_cont.measurable.pow_const _).ennreal_ofReal

/-- `m ∈ ℤ³` as a vector in `ℝ³`. -/
noncomputable def zv (m : Fin 3 → ℤ) : E3 := WithLp.toLp 2 fun i => (m i : ℝ)

theorem zv_add (m n : Fin 3 → ℤ) : zv (m + n) = zv m + zv n := by ext i; simp [zv]
theorem zv_neg (m : Fin 3 → ℤ) : zv (-m) = -zv m := by ext i; simp [zv]

theorem wg_zv (m : Fin 3 → ℤ) : wg (zv m) = jap2 m := by
  unfold wg jap2 zv
  rw [EuclideanSpace.norm_sq_eq]; simp

/-- Comparison of the lattice weight with `jap2`, for `|ρ| ≤ B`. -/
theorem jap_le {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (m : Fin 3 → ℤ) {ρ : E3} (hρ : ‖ρ‖ ≤ B) :
    jap2 m ≤ (1 + κ⁻¹ ^ 2) * (2 * (1 + B ^ 2)) * wg (κ • zv m + ρ) := by
  have h1 : jap2 m ≤ (1 + κ⁻¹ ^ 2) * wg (κ • zv m) := by
    rw [← wg_zv]; unfold wg
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ, mul_pow]
    have e : κ⁻¹ ^ 2 * (κ ^ 2 * ‖zv m‖ ^ 2) = ‖zv m‖ ^ 2 := by field_simp
    nlinarith [sq_nonneg κ⁻¹, mul_nonneg (sq_nonneg κ) (sq_nonneg ‖zv m‖)]
  have h2 := wg_add (κ • zv m + ρ) (-ρ)
  rw [add_neg_cancel_right, wg_neg] at h2
  have h3 : wg ρ ≤ 1 + B ^ 2 := by
    unfold wg; have := pow_le_pow_left₀ (norm_nonneg ρ) hρ 2; linarith
  have h4 : 0 ≤ 1 + κ⁻¹ ^ 2 := by positivity
  have h5 := wg_pos (κ • zv m + ρ)
  calc jap2 m ≤ (1 + κ⁻¹ ^ 2) * wg (κ • zv m) := h1
    _ ≤ (1 + κ⁻¹ ^ 2) * (2 * wg (κ • zv m + ρ) * wg ρ) := mul_le_mul_of_nonneg_left h2 h4
    _ ≤ (1 + κ⁻¹ ^ 2) * (2 * wg (κ • zv m + ρ) * (1 + B ^ 2)) := by gcongr
    _ = _ := by ring

theorem jsum_fin : ∑' m : Fin 3 → ℤ, ENNReal.ofReal (jap2 m ^ (-(2 : ℝ))) ≠ ⊤ := by
  have h := summable_jap2 (α := 2) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => Real.rpow_nonneg (jap2_pos m).le _) h]
  exact ENNReal.ofReal_ne_top

theorem lat_sum {κ N : ℝ} (hκ : 0 < κ) (hN : 2 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ η : E3, ∑' m : Fin 3 → ℤ, Jw N (κ • zv m - η) ≤ C := by
  set A := (1 + κ⁻¹ ^ 2) * (2 * (1 + (2 * κ) ^ 2))
  have hA : 0 < A := by positivity
  refine ⟨ENNReal.ofReal (A ^ (2 : ℝ)) * ∑' m : Fin 3 → ℤ, ENNReal.ofReal (jap2 m ^ (-(2 : ℝ))),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top jsum_fin, fun η => ?_⟩
  set m0 : Fin 3 → ℤ := fun i => round (η i / κ)
  set ρ : E3 := κ • zv m0 - η
  have hρ : ‖ρ‖ ≤ 2 * κ := by
    have h1 : ‖ρ‖ ^ 2 ≤ (2 * κ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i, ‖ρ i‖ ^ 2 ≤ ∑ _i : Fin 3, κ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h2 := abs_sub_round (η i / κ)
            have h3 : ρ i = -(κ * (η i / κ - round (η i / κ))) := by
              simp only [ρ, m0, zv, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              field_simp; ring
            rw [h3, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hκ, mul_pow]
            have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
            nlinarith [sq_nonneg κ]
        _ ≤ _ := by simp; nlinarith [sq_nonneg κ]
    exact le_of_sq_le_sq h1 (by positivity)
  rw [← (Equiv.addRight m0).tsum_eq, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  show Jw N (κ • zv (m + m0) - η) ≤ _
  have e : κ • zv (m + m0) - η = κ • zv m + ρ := by rw [zv_add, smul_add, add_sub_assoc]
  rw [e]; unfold Jw
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set w := wg (κ • zv m + ρ)
  have hw : 1 ≤ w := wg_ge _
  have h5 : jap2 m ≤ A * w := jap_le hκ (by positivity) m hρ
  have hj := jap2_pos m
  calc w ^ (-N) ≤ w ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hw (by linarith)
    _ = A ^ (2 : ℝ) * (A * w) ^ (-(2 : ℝ)) := by
        rw [Real.mul_rpow hA.le (by linarith), Real.rpow_neg hA.le, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ A ^ (2 : ℝ) * jap2 m ^ (-(2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hj h5 (by norm_num)) (by positivity)

/-- Rotated and translated lattice points. -/
theorem lat_sum' {κ N : ℝ} (hκ : 0 < κ) (hN : 2 ≤ N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (σ η : E3),
      ∑' m : Fin 3 → ℤ, Jw N (O (κ • zv m + σ) - η) ≤ C := by
  obtain ⟨C, hC, h⟩ := lat_sum hκ hN
  refine ⟨C, hC, fun O σ η => (le_of_eq ?_).trans (h (O.symm η - σ))⟩
  refine tsum_congr fun m => ?_
  have e : O (κ • zv m + σ) - η = O (κ • zv m - (O.symm η - σ)) := by
    rw [map_sub, map_sub, O.apply_symm_apply, map_add]; abel
  rw [e]; unfold Jw; rw [wg_iso]

/-- Admissible functions. -/
structure Adm (K : Set E3) (p : E3 → ℂ) : Prop where
  cont : Continuous p
  supp : ∀ x, x ∉ K → p x = 0
  four : Integrable (𝓕 p)

theorem Adm.int {K : Set E3} {p : E3 → ℂ} (h : Adm K p) (hK : IsCompact K) : Integrable p :=
  h.cont.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h.supp)

theorem exists_cut {K : Set E3} (hK : IsCompact K) : ∃ ψ : 𝓢(E3, ℂ), ∀ x ∈ K, ψ x = 1 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set f : ContDiffBump (0 : E3) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have h1 : ContDiff ℝ ∞ fun x => ((f x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp f.contDiff
  have h2 : HasCompactSupport fun x => ((f x : ℝ) : ℂ) := f.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  refine ⟨h2.toSchwartzMap h1, fun x hx => ?_⟩
  show ((f x : ℝ) : ℂ) = 1
  have : f x = 1 := f.one_of_mem_closedBall (by
    have := hR hx
    rw [Metric.mem_closedBall] at this ⊢
    show dist x 0 ≤ |R| + 1
    linarith [le_abs_self R])
  rw [this]; simp

theorem schwartz_decay (φ : 𝓢(E3, ℂ)) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖φ ξ‖ ≤ C * wg ξ ^ (-N) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * |N|)
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, (1 + ‖x‖) ^ n * ‖iteratedFDeriv ℝ 0 φ x‖ ≤ C :=
    ⟨_, fun x => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n, 0)) le_rfl le_rfl φ x⟩
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ (1 + ‖(0 : E3)‖) ^ n * ‖iteratedFDeriv ℝ 0 φ 0‖).trans (hC 0)
  refine ⟨C, hC0, fun ξ => ?_⟩
  have h1 := hC ξ
  rw [norm_iteratedFDeriv_zero] at h1
  have hw := wg_pos ξ
  have h2 : wg ξ ^ N ≤ (1 + ‖ξ‖) ^ n := by
    have h3 : wg ξ ≤ (1 + ‖ξ‖) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; unfold wg; nlinarith [norm_nonneg ξ]
    calc wg ξ ^ N ≤ wg ξ ^ |N| := Real.rpow_le_rpow_of_exponent_le (wg_ge ξ) (le_abs_self N)
      _ ≤ ((1 + ‖ξ‖) ^ (2 : ℝ)) ^ |N| := Real.rpow_le_rpow hw.le h3 (abs_nonneg _)
      _ = (1 + ‖ξ‖) ^ (2 * |N|) := by rw [← Real.rpow_mul (by positivity)]
      _ ≤ (1 + ‖ξ‖) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) hn
      _ = _ := Real.rpow_natCast _ _
  have hwN : 0 < wg ξ ^ N := Real.rpow_pos_of_pos hw _
  rw [Real.rpow_neg hw.le, ← div_eq_mul_inv, le_div_iff₀ hwN, mul_comm]
  exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1

theorem lcm {f : E3 → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) : ∫⁻ η, c * f η = c * ∫⁻ η, f η :=
  lintegral_const_mul c hf

theorem lcm2 {f g : E3 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (c : ℝ≥0∞) :
    ∫⁻ η, c * (f η * g η) = c * ∫⁻ η, f η * g η := lcm (hf.mul hg) c

theorem lcm3 {f g h : E3 → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (c : ℝ≥0∞) :
    ∫⁻ η, c * (f η * g η * h η) = c * ∫⁻ η, f η * g η * h η := lcm ((hf.mul hg).mul hh) c

theorem tsum2 {f : E3 → ℝ≥0∞} {g : (Fin 3 → ℤ) → E3 → ℝ≥0∞} (hf : Measurable f)
    (hg : ∀ m, Measurable (g m)) : ∑' m, ∫⁻ η, f η * g m η = ∫⁻ η, f η * ∑' m, g m η := by
  have h : ∀ m, AEMeasurable (fun η => f η * g m η) volume := fun m => (hf.mul (hg m)).aemeasurable
  rw [← lintegral_tsum h]
  exact lintegral_congr fun η => ENNReal.tsum_mul_left

/-- `𝓕p = 𝓕p ⋆ 𝓕ψ`. -/
theorem repro {K : Set E3} (hK : IsCompact K) {ψ : 𝓢(E3, ℂ)} (hψ : ∀ x ∈ K, ψ x = 1) {p : E3 → ℂ}
    (hp : Adm K p) (ξ : E3) : 𝓕 p ξ = ∫ η, 𝓕 p η * (𝓕 ψ : 𝓢(E3, ℂ)) (ξ - η) := by
  have hpi := hp.int hK
  have hrep := inv_rep hp.cont hpi hp.four
  have e1 : 𝓕 p ξ = ∫ x, ψ x * Complex.exp (↑(-(2 * π * ⟪x, ξ⟫)) * Complex.I) * p x := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I) • p x = _
    by_cases hx : x ∈ K
    · show _ = ψ x * Complex.exp (↑(-(2 * π * ⟪x, ξ⟫)) * Complex.I) * p x
      rw [hψ x hx, one_mul, smul_eq_mul]; congr 3; push_cast; ring
    · show _ = ψ x * Complex.exp (↑(-(2 * π * ⟪x, ξ⟫)) * Complex.I) * p x
      rw [hp.supp x hx, smul_zero, mul_zero]
  have hint : Integrable (fun w : E3 × E3 => ψ w.1 * 𝓕 p w.2) (volume.prod volume) :=
    ψ.integrable.mul_prod hp.four
  set G : E3 × E3 → ℂ := fun w => Complex.exp (↑(2 * π * ⟪w.2 - ξ, w.1⟫) * Complex.I) * (ψ w.1 * 𝓕 p w.2)
  have hG : Integrable G (volume.prod volume) := by
    have hc : Continuous fun w : E3 × E3 => Complex.exp (↑(2 * π * ⟪w.2 - ξ, w.1⟫) * Complex.I) := by
      fun_prop
    refine hint.norm.mono' (hc.aestronglyMeasurable.mul hint.1) (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have e2 : ∀ x, ψ x * Complex.exp (↑(-(2 * π * ⟪x, ξ⟫)) * Complex.I) * p x = ∫ η, G (x, η) := by
    intro x
    rw [hrep x, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    show ψ x * Complex.exp (↑(-(2 * π * ⟪x, ξ⟫)) * Complex.I) *
      (Complex.exp (↑(2 * π * ⟪η, x⟫) * Complex.I) • 𝓕 p η) = _
    have e3 : Complex.exp (↑(2 * π * ⟪η - ξ, x⟫) * Complex.I) =
        Complex.exp (↑(-(2 * π * ⟪x, ξ⟫)) * Complex.I) * Complex.exp (↑(2 * π * ⟪η, x⟫) * Complex.I) := by
      rw [← Complex.exp_add, inner_sub_left, real_inner_comm x ξ]; congr 1; push_cast; ring
    simp only [G]; rw [e3, smul_eq_mul]; ring
  rw [e1]
  simp_rw [e2]
  rw [integral_integral_swap hG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  show ∫ x, G (x, η) = 𝓕 p η * (𝓕 ψ : 𝓢(E3, ℂ)) (ξ - η)
  have e6 : (𝓕 ψ : 𝓢(E3, ℂ)) (ξ - η) = 𝓕 (ψ : E3 → ℂ) (ξ - η) := by rw [SchwartzMap.fourier_coe]
  rw [e6, Real.fourier_eq' (ψ : E3 → ℂ), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show G (x, η) = 𝓕 p η * (Complex.exp (↑(-2 * π * ⟪x, ξ - η⟫) * Complex.I) • ψ x)
  have e4 : (2 * π * ⟪η - ξ, x⟫ : ℝ) = -2 * π * ⟪x, ξ - η⟫ := by
    rw [real_inner_comm, ← neg_sub ξ η, inner_neg_right]; ring
  simp only [G]; rw [e4, smul_eq_mul]; ring

theorem point_bound {K : Set E3} (hK : IsCompact K) (N : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ p : E3 → ℂ, Adm K p → ∀ ξ,
      ‖𝓕 p ξ‖ₑ ^ (2 : ℝ) ≤ C * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw N (ξ - η) := by
  obtain ⟨ψ, hψ⟩ := exists_cut hK
  obtain ⟨B, hB, hdec⟩ := schwartz_decay (𝓕 ψ) N
  set κ : E3 → ℝ≥0∞ := fun ζ => ‖(𝓕 ψ : 𝓢(E3, ℂ)) ζ‖ₑ
  have hκm : Measurable κ := (𝓕 ψ : 𝓢(E3, ℂ)).continuous.measurable.enorm
  set I := ∫⁻ ζ, κ ζ
  have hI : I ≠ ⊤ := (𝓕 ψ : 𝓢(E3, ℂ)).integrable.hasFiniteIntegral.ne
  refine ⟨I * ENNReal.ofReal B, ENNReal.mul_ne_top hI ENNReal.ofReal_ne_top, fun p hp ξ => ?_⟩
  have hFm : Measurable fun η => ‖𝓕 p η‖ₑ := (fourier_cont_of_int (hp.int hK)).measurable.enorm
  have hκ' : Measurable fun η => κ (ξ - η) := hκm.comp (measurable_const.sub measurable_id)
  have h1 : ‖𝓕 p ξ‖ₑ ≤ ∫⁻ η, ‖𝓕 p η‖ₑ * κ (ξ - η) := by
    rw [repro hK hψ hp ξ]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun η => ?_)
    rw [enorm_mul]
  -- Cauchy–Schwarz
  have h2 : ∫⁻ η, ‖𝓕 p η‖ₑ * κ (ξ - η) ≤
      (∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * κ (ξ - η)) ^ (1 / 2 : ℝ) * I ^ (1 / 2 : ℝ) := by
    have e : ∀ η, ‖𝓕 p η‖ₑ * κ (ξ - η) =
        (‖𝓕 p η‖ₑ * κ (ξ - η) ^ (1 / 2 : ℝ)) * κ (ξ - η) ^ (1 / 2 : ℝ) := fun η => by
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    simp_rw [e]
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.two_two)
      (hFm.mul (hκ'.pow_const (1 / 2 : ℝ))).aemeasurable (hκ'.pow_const (1 / 2 : ℝ)).aemeasurable
    refine h.trans (le_of_eq ?_)
    have e5 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
      rw [← ENNReal.rpow_mul]; norm_num
    congr 2
    · refine lintegral_congr fun η => ?_
      show (‖𝓕 p η‖ₑ * κ (ξ - η) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = _
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e5]
    · simp only [e5]
      exact lintegral_sub_left_eq_self κ ξ
  have h3 : ‖𝓕 p ξ‖ₑ ^ (2 : ℝ) ≤ (∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * κ (ξ - η)) * I := by
    refine (ENNReal.rpow_le_rpow (h1.trans h2) (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  refine h3.trans ?_
  have h4 : ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * κ (ξ - η) ≤
      ENNReal.ofReal B * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw N (ξ - η) := by
    have mJ : Measurable fun η => Jw N (ξ - η) := (Jw_meas N).comp (measurable_const.sub measurable_id)
    rw [← lcm2 (hFm.pow_const _) mJ]
    refine lintegral_mono fun η => ?_
    have h5 : κ (ξ - η) ≤ ENNReal.ofReal B * Jw N (ξ - η) := by
      simp only [κ, Jw]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hB]
      exact ENNReal.ofReal_le_ofReal (hdec _)
    calc _ ≤ ‖𝓕 p η‖ₑ ^ (2 : ℝ) * (ENNReal.ofReal B * Jw N (ξ - η)) := by gcongr
      _ = _ := by ring
  calc _ ≤ (ENNReal.ofReal B * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw N (ξ - η)) * I := by gcongr
    _ = _ := by ring

theorem Jw_sub_comm (N : ℝ) (x y : E3) : Jw N (x - y) = Jw N (y - x) := by
  unfold Jw; rw [← neg_sub, wg_neg]

/-- `(1+|x|²)^s ≤ 2^s (1+|y|²)^s (1+|x−y|²)^s`. -/
theorem peetre {s : ℝ} (hs : 0 ≤ s) (x y : E3) :
    ENNReal.ofReal (wg x ^ s) ≤ ENNReal.ofReal (2 ^ s) * ENNReal.ofReal (wg y ^ s) *
      ENNReal.ofReal (wg (x - y) ^ s) := by
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg (wg_pos y).le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.mul_rpow (by norm_num) (wg_pos y).le, ← Real.mul_rpow (by have := wg_pos y; positivity) (wg_pos _).le]
  refine Real.rpow_le_rpow (wg_pos x).le ?_ hs
  have := wg_add y (x - y)
  rwa [add_sub_cancel] at this

theorem wg_Jw {s N : ℝ} (x : E3) : ENNReal.ofReal (wg x ^ s) * Jw (N + s) x = Jw N x := by
  unfold Jw
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (wg_pos x).le _), ← Real.rpow_add (wg_pos x)]
  congr 2; ring

/-- **Weighted sampling**. -/
theorem sample_weight {K : Set E3} (hK : IsCompact K) {κ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ p : E3 → ℂ, Adm K p → ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (σ : E3),
      ∑' m : Fin 3 → ℤ, ENNReal.ofReal (wg (O (κ • zv m + σ)) ^ s) *
          ‖𝓕 p (O (κ • zv m + σ))‖ₑ ^ (2 : ℝ) ≤
        C * ∫⁻ η, ENNReal.ofReal (wg η ^ s) * ‖𝓕 p η‖ₑ ^ (2 : ℝ) := by
  obtain ⟨C1, hC1, h1⟩ := point_bound hK (2 + s)
  obtain ⟨C2, hC2, h2⟩ := lat_sum' hκ (le_refl (2 : ℝ))
  refine ⟨C1 * ENNReal.ofReal (2 ^ s) * C2,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC1 ENNReal.ofReal_ne_top) hC2, fun p hp O σ => ?_⟩
  set ν : (Fin 3 → ℤ) → E3 := fun m => O (κ • zv m + σ)
  have hFm : Measurable fun η => ‖𝓕 p η‖ₑ ^ (2 : ℝ) :=
    (fourier_cont_of_int (hp.int hK)).measurable.enorm.pow_const _
  have hwm : Measurable fun η : E3 => ENNReal.ofReal (wg η ^ s) :=
    (wg_cont.measurable.pow_const _).ennreal_ofReal
  have hJ : ∀ m, Measurable fun η => Jw 2 (ν m - η) := fun m =>
    (Jw_meas 2).comp (measurable_const.sub measurable_id)
  have step : ∀ m, ENNReal.ofReal (wg (ν m) ^ s) * ‖𝓕 p (ν m)‖ₑ ^ (2 : ℝ) ≤
      C1 * ENNReal.ofReal (2 ^ s) * ∫⁻ η, ENNReal.ofReal (wg η ^ s) * ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (ν m - η) := by
    intro m
    calc _ ≤ ENNReal.ofReal (wg (ν m) ^ s) * (C1 * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw (2 + s) (ν m - η)) := by
          exact mul_le_mul' le_rfl (h1 p hp _)
      _ = C1 * ∫⁻ η, ENNReal.ofReal (wg (ν m) ^ s) * (‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw (2 + s) (ν m - η)) := by
          have mJ : Measurable fun η => Jw (2 + s) (ν m - η) :=
            (Jw_meas _).comp (measurable_const.sub measurable_id)
          rw [lcm2 hFm mJ]; ring
      _ ≤ C1 * ∫⁻ η, ENNReal.ofReal (2 ^ s) *
            (ENNReal.ofReal (wg η ^ s) * ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (ν m - η)) := by
          refine mul_le_mul' le_rfl (lintegral_mono fun η => ?_)
          calc _ ≤ (ENNReal.ofReal (2 ^ s) * ENNReal.ofReal (wg η ^ s) * ENNReal.ofReal (wg (ν m - η) ^ s)) *
                (‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw (2 + s) (ν m - η)) := mul_le_mul' (peetre hs _ _) le_rfl
            _ = ENNReal.ofReal (2 ^ s) * (ENNReal.ofReal (wg η ^ s) * ‖𝓕 p η‖ₑ ^ (2 : ℝ) *
                (ENNReal.ofReal (wg (ν m - η) ^ s) * Jw (2 + s) (ν m - η))) := by ring
            _ = _ := by rw [wg_Jw]
      _ = _ := by rw [lcm3 hwm hFm (hJ m)]; ring
  calc _ ≤ ∑' m, C1 * ENNReal.ofReal (2 ^ s) *
        ∫⁻ η, ENNReal.ofReal (wg η ^ s) * ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (ν m - η) := ENNReal.tsum_le_tsum step
    _ = C1 * ENNReal.ofReal (2 ^ s) *
        ∫⁻ η, ENNReal.ofReal (wg η ^ s) * ‖𝓕 p η‖ₑ ^ (2 : ℝ) * ∑' m, Jw 2 (ν m - η) := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum2 (hwm.mul hFm) hJ
    _ ≤ C1 * ENNReal.ofReal (2 ^ s) * ∫⁻ η, ENNReal.ofReal (wg η ^ s) * ‖𝓕 p η‖ₑ ^ (2 : ℝ) * C2 := by
        exact mul_le_mul' le_rfl (lintegral_mono fun η => mul_le_mul' le_rfl (h2 O σ η))
    _ = _ := by
        have e : ∫⁻ η, ENNReal.ofReal (wg η ^ s) * ‖𝓕 p η‖ₑ ^ (2 : ℝ) * C2 =
            (∫⁻ η, ENNReal.ofReal (wg η ^ s) * ‖𝓕 p η‖ₑ ^ (2 : ℝ)) * C2 :=
          lintegral_mul_const C2 (hwm.mul hFm)
        rw [e]; ring

/-- **Double sampling**: each `ℓ` has its own isometry. -/
theorem sample_double {K : Set E3} (hK : IsCompact K) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ p : E3 → ℂ, Adm K p → ∀ (O : (Fin 3 → ℤ) → (E3 ≃ₗᵢ[ℝ] E3)) (σ : E3),
      ∑' ℓ : Fin 3 → ℤ, ∑' m : Fin 3 → ℤ, Jw 2 (O ℓ (κ • zv m + σ)) *
          ‖𝓕 p (κ • zv ℓ - O ℓ (κ • zv m + σ))‖ₑ ^ (2 : ℝ) ≤
        C * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) := by
  obtain ⟨C1, hC1, h1⟩ := point_bound hK (2 + 2)
  obtain ⟨C2, hC2, h2⟩ := lat_sum' hκ (le_refl (2 : ℝ))
  refine ⟨C1 * ENNReal.ofReal (2 ^ (2 : ℝ)) * C2 * C2, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hC1 ENNReal.ofReal_ne_top) hC2) hC2, fun p hp O σ => ?_⟩
  set A := ENNReal.ofReal (2 ^ (2 : ℝ))
  have hFm : Measurable fun η => ‖𝓕 p η‖ₑ ^ (2 : ℝ) :=
    (fourier_cont_of_int (hp.int hK)).measurable.enorm.pow_const _
  have hJ : ∀ (N : ℝ) (x : E3), Measurable fun η => Jw N (x - η) := fun N x =>
    (Jw_meas N).comp (measurable_const.sub measurable_id)
  -- `J₂(μ) J₄(x−μ) ≤ A J₂(x) J₂(x−μ)`
  have hJJ : ∀ x μ : E3, Jw 2 μ * Jw (2 + 2) (x - μ) ≤ A * (Jw 2 x * Jw 2 (x - μ)) := by
    intro x μ
    have hx := wg_pos x; have hm := wg_pos μ; have hd := wg_pos (x - μ)
    unfold Jw
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : wg x ≤ 2 * wg μ * wg (x - μ) := by
      have := wg_add μ (x - μ); rwa [add_sub_cancel] at this
    have h4 : wg x ^ (2 : ℝ) ≤ 2 ^ (2 : ℝ) * wg μ ^ (2 : ℝ) * wg (x - μ) ^ (2 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hm.le, ← Real.mul_rpow (by positivity) hd.le]
      exact Real.rpow_le_rpow hx.le h3 (by norm_num)
    rw [show -((2 : ℝ) + 2) = -2 + -2 by ring, Real.rpow_add hd]
    simp only [Real.rpow_neg hx.le, Real.rpow_neg hm.le, Real.rpow_neg hd.le]
    have px : 0 < wg x ^ (2 : ℝ) := by positivity
    have pm : 0 < wg μ ^ (2 : ℝ) := by positivity
    have pd : 0 < wg (x - μ) ^ (2 : ℝ) := by positivity
    have h5 : (wg μ ^ (2 : ℝ))⁻¹ * (wg (x - μ) ^ (2 : ℝ))⁻¹ ≤ 2 ^ (2 : ℝ) * (wg x ^ (2 : ℝ))⁻¹ := by
      rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ px, inv_mul_le_iff₀ (by positivity)]
      linarith
    calc _ = ((wg μ ^ (2 : ℝ))⁻¹ * (wg (x - μ) ^ (2 : ℝ))⁻¹) * (wg (x - μ) ^ (2 : ℝ))⁻¹ := by ring
      _ ≤ (2 ^ (2 : ℝ) * (wg x ^ (2 : ℝ))⁻¹) * (wg (x - μ) ^ (2 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have step : ∀ ℓ, ∑' m : Fin 3 → ℤ, Jw 2 (O ℓ (κ • zv m + σ)) *
      ‖𝓕 p (κ • zv ℓ - O ℓ (κ • zv m + σ))‖ₑ ^ (2 : ℝ) ≤
      C1 * A * C2 * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (κ • zv ℓ - η) := by
    intro ℓ
    set μ : (Fin 3 → ℤ) → E3 := fun m => O ℓ (κ • zv m + σ)
    have s1 : ∀ m, Jw 2 (μ m) * ‖𝓕 p (κ • zv ℓ - μ m)‖ₑ ^ (2 : ℝ) ≤
        C1 * A * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (κ • zv ℓ - η) * Jw 2 (μ m - (κ • zv ℓ - η)) := by
      intro m
      calc _ ≤ Jw 2 (μ m) * (C1 * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw (2 + 2) (κ • zv ℓ - μ m - η)) := by
            exact mul_le_mul' le_rfl (h1 p hp _)
        _ = C1 * ∫⁻ η, Jw 2 (μ m) * (‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw (2 + 2) (κ • zv ℓ - μ m - η)) := by
            rw [lcm2 hFm (hJ _ _)]; ring
        _ ≤ C1 * ∫⁻ η, A * (‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (κ • zv ℓ - η) * Jw 2 (μ m - (κ • zv ℓ - η))) := by
            refine mul_le_mul' le_rfl (lintegral_mono fun η => ?_)
            have e : κ • zv ℓ - μ m - η = (κ • zv ℓ - η) - μ m := by abel
            rw [e, Jw_sub_comm 2 (μ m)]
            calc _ = ‖𝓕 p η‖ₑ ^ (2 : ℝ) * (Jw 2 (μ m) * Jw (2 + 2) (κ • zv ℓ - η - μ m)) := by ring
              _ ≤ ‖𝓕 p η‖ₑ ^ (2 : ℝ) * (A * (Jw 2 (κ • zv ℓ - η) * Jw 2 (κ • zv ℓ - η - μ m))) :=
                  mul_le_mul' le_rfl (hJJ _ _)
              _ = _ := by ring
        _ = _ := by
            have hm3 : Measurable fun η => Jw 2 (μ m - (κ • zv ℓ - η)) :=
              (Jw_meas 2).comp (measurable_const.sub (measurable_const.sub measurable_id))
            rw [lcm3 hFm (hJ _ _) hm3]; ring
    calc _ ≤ ∑' m, C1 * A * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (κ • zv ℓ - η) *
          Jw 2 (μ m - (κ • zv ℓ - η)) := ENNReal.tsum_le_tsum s1
      _ = C1 * A * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (κ • zv ℓ - η) *
          ∑' m, Jw 2 (μ m - (κ • zv ℓ - η)) := by
          have hm3 : ∀ m, Measurable fun η => Jw 2 (μ m - (κ • zv ℓ - η)) := fun m =>
            (Jw_meas 2).comp (measurable_const.sub (measurable_const.sub measurable_id))
          rw [ENNReal.tsum_mul_left]
          congr 1
          exact tsum2 (hFm.mul (hJ _ _)) hm3
      _ ≤ C1 * A * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (κ • zv ℓ - η) * C2 := by
          exact mul_le_mul' le_rfl (lintegral_mono fun η => mul_le_mul' le_rfl (h2 (O ℓ) σ _))
      _ = _ := by
          have e : ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (κ • zv ℓ - η) * C2 =
              (∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (κ • zv ℓ - η)) * C2 :=
            lintegral_mul_const C2 (hFm.mul (hJ _ _))
          rw [e]; ring
  calc _ ≤ ∑' ℓ, C1 * A * C2 * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * Jw 2 (κ • zv ℓ - η) :=
        ENNReal.tsum_le_tsum step
    _ = C1 * A * C2 * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * ∑' ℓ : Fin 3 → ℤ, Jw 2 (κ • zv ℓ - η) := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact tsum2 hFm fun ℓ => hJ _ _
    _ ≤ C1 * A * C2 * ∫⁻ η, ‖𝓕 p η‖ₑ ^ (2 : ℝ) * C2 := by
        refine mul_le_mul' le_rfl (lintegral_mono fun η => mul_le_mul' le_rfl ?_)
        have := h2 (LinearIsometryEquiv.refl ℝ E3) 0 η
        simpa using this
    _ = _ := by rw [lintegral_mul_const _ hFm]; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sample_weight
#print axioms PaperVerify.IM8.sample_double
