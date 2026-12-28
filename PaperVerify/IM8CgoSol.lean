import PaperVerify.IM8CgoFun

/-!
# lem:cgo: coefficients, absolute convergence and the residual

`Sw c = Σ⟨m⟩⁴|c_m|²` (`jap2 m = ⟨m⟩²`).
* `l1_of`: `Σ|c_m| ≤ J₁ (Sw c)^{1/2}`;
* `cgo_coeff`: the solution of `σ_m c_m = g_m + Σ_k q_k c_{m−k}`;
* `prod_series`: `q(x)(1 + R(x)) = Σ_m h_m e^{2πi⟨ν_m,x⟩}` in the box, `h_m = σ_m c_m`;
* **`cgo_fun`**: the function form of lem:cgo.
-/

open MeasureTheory Set FourierTransform Filter Metric Laplacian InnerProductSpace
open scoped Real ENNReal RealInnerProductSpace Topology ComplexConjugate

namespace PaperVerify.IM8

/-- `Σ⟨m⟩⁴|c_m|²`. -/
noncomputable def Sw (c : (Fin 3 → ℤ) → ℂ) : ℝ≥0∞ := ∑' m, (ENNReal.ofReal (jap2 m) * ‖c m‖ₑ) ^ (2 : ℝ)

theorem one_le_jap (m : Fin 3 → ℤ) : 1 ≤ jap2 m := by
  unfold jap2; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (m i : ℝ)]

theorem Wt_two (m : Fin 3 → ℤ) : Wt 2 m = ENNReal.ofReal (jap2 m) := by unfold Wt; norm_num

/-- `Σ⟨m⟩^{-4}`. -/
noncomputable def Js : ℝ≥0∞ := ∑' k : Fin 3 → ℤ, (ENNReal.ofReal (jap2 k))⁻¹ ^ (2 : ℝ)

theorem Js_fin : Js ≠ ⊤ := by
  have e : Js = ∑' m : Fin 3 → ℤ, ENNReal.ofReal (jap2 m ^ (-(2 : ℝ))) := by
    unfold Js; refine tsum_congr fun m => ?_
    rw [← Wt_two, Wt_inv_sq]
  rw [e]; exact jsum_fin

noncomputable def J1 : ℝ := (Js ^ (1 / 2 : ℝ)).toReal
theorem J1_nn : 0 ≤ J1 := ENNReal.toReal_nonneg

theorem summable_of_enorm {ι : Type*} {c : ι → ℂ} (h : ∑' m, ‖c m‖ₑ ≠ ⊤) : Summable fun m => ‖c m‖ := by
  have h' : ∑' m, ((‖c m‖₊ : NNReal) : ℝ≥0∞) ≠ ⊤ := h
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h')

theorem l1_of {c : (Fin 3 → ℤ) → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : Sw c ≤ ENNReal.ofReal (B ^ 2)) :
    (Summable fun m => ‖c m‖) ∧ ∑' m, ‖c m‖ ≤ J1 * B := by
  have h1 := l1_le 2 fun m => ‖c m‖ₑ
  simp only [Wt_two] at h1
  have h2 : (∑' m, (ENNReal.ofReal (jap2 m) * ‖c m‖ₑ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal B := by
    refine (ENNReal.rpow_le_rpow h (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hB]
  have hJ : Js ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) Js_fin
  have h3 : ∑' m, ‖c m‖ₑ ≤ ENNReal.ofReal (J1 * B) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul J1_nn, J1, ENNReal.ofReal_toReal hJ]
    exact mul_le_mul' le_rfl h2
  have hs := summable_of_enorm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3)
  refine ⟨hs, ?_⟩
  have e : ∑' m, ‖c m‖ₑ = ENNReal.ofReal (∑' m, ‖c m‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => norm_nonneg _) hs]
    exact tsum_congr fun m => (ofReal_norm _).symm
  rw [e] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg J1_nn hB)).mp h3

local notation "L2" => lp (fun _ : Fin 3 → ℤ => ℂ) 2

theorem wmul_enorm (m : Fin 3 → ℤ) (z : ℂ) :
    ‖((jap2 m : ℝ) : ℂ) * z‖ₑ = ENNReal.ofReal (jap2 m) * ‖z‖ₑ := by
  rw [enorm_mul, ← ofReal_norm ((jap2 m : ℝ) : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos (jap2_pos m)]

/-- The weighted coefficients as an element of `ℓ²`. -/
noncomputable def wL (c : (Fin 3 → ℤ) → ℂ) (h : Sw c ≠ ⊤) : L2 :=
  ⟨fun m => ((jap2 m : ℝ) : ℂ) * c m, memℓp_of_sumsq (by simp_rw [wmul_enorm]; exact h)⟩

theorem norm_of_sumsq {x : L2} {B : ℝ} (hB : 0 ≤ B) (h : ∑' m, ‖x m‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (B ^ 2)) :
    ‖x‖ ≤ B := by
  rw [sumsq_lp, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), Real.rpow_two] at h
  exact le_of_sq_le_sq h hB

noncomputable def J2 : ℝ := ((2 * ENNReal.ofReal 2 ^ (2 : ℝ) * (Js + Js)) ^ (1 / 2 : ℝ)).toReal
theorem J2_nn : 0 ≤ J2 := ENNReal.toReal_nonneg

/-- **The coefficient equation**. -/
theorem cgo_coeff {g qs sy : (Fin 3 → ℤ) → ℂ} {B T : ℝ} (hB : 0 ≤ B) (hT : 0 < T)
    (hg : Sw g ≤ ENNReal.ofReal (B ^ 2)) (hq : Sw qs ≤ ENNReal.ofReal (B ^ 2)) (hsy : ∀ m, T ≤ ‖sy m‖)
    (hsmall : (J2 + 1) * B / T ≤ 1 / 2) :
    ∃ c : (Fin 3 → ℤ) → ℂ, (∀ m, sy m * c m = g m + ∑' k, qs k * c (m - k)) ∧
      Sw c ≤ ENNReal.ofReal ((2 * ((J2 + 1) * B) / T) ^ 2) ∧
      Sw (fun m => sy m * c m) ≤ ENNReal.ofReal ((2 * ((J2 + 1) * B)) ^ 2) := by
  set Kc := (J2 + 1) * B
  have hKc : 0 ≤ Kc := mul_nonneg (by linarith [J2_nn]) hB
  have hgt : Sw g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg
  set A : ℝ≥0∞ := 2 * ENNReal.ofReal 2 ^ (2 : ℝ) * (Js + Js)
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) (ENNReal.add_ne_top.mpr ⟨Js_fin, Js_fin⟩)
  have hCEe : CE jap2 jap2 2 qs = A * Sw qs := rfl
  have hCE : CE jap2 jap2 2 qs ≠ ⊤ := by
    rw [hCEe]; exact ENNReal.mul_ne_top hAt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq)
  have hCEb : (CE jap2 jap2 2 qs).toReal ^ (1 / 2 : ℝ) ≤ Kc := by
    rw [ENNReal.toReal_rpow]
    have h1 : CE jap2 jap2 2 qs ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (J2 * B) := by
      rw [hCEe, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_mul J2_nn, J2,
        ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAt)]
      refine mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow hq (by norm_num)).trans (le_of_eq ?_))
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hB]
    refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg J2_nn hB) h1).trans ?_
    simp only [Kc]; nlinarith
  have hgn : ‖wL g hgt‖ ≤ Kc := by
    have : ‖wL g hgt‖ ≤ B := norm_of_sumsq hB (by
      refine le_trans (le_of_eq ?_) hg
      exact tsum_congr fun m => by rw [← wmul_enorm]; rfl)
    have hJ := J2_nn
    simp only [Kc]; nlinarith
  have hq1 : Summable fun k => ‖qs k‖ := (l1_of hB hq).1
  set MQ : L2 →L[ℂ] L2 := mulQ (d := Fin 3) (w := jap2) (wq := jap2) (K := 2) one_le_jap one_le_jap jap2_split qs hq1 hCE
  obtain ⟨r, hr, hrn⟩ := lem_cgo_mulQ sy hT hsy one_le_jap one_le_jap (K := 2) jap2_split qs hq1 hCE
    hCEb (wL g hgt) hgn hsmall
  have hjc : ∀ m : Fin 3 → ℤ, ((jap2 m : ℝ) : ℂ) ≠ 0 := fun m => by exact_mod_cast (jap2_pos m).ne'
  have hsy0 : ∀ m, sy m ≠ 0 := fun m => norm_pos_iff.mp (hT.trans_le (hsy m))
  set Y : L2 := wL g hgt + MQ r
  set c : (Fin 3 → ℤ) → ℂ := fun m => r m / ((jap2 m : ℝ) : ℂ)
  have hrY : ∀ m, r m = Y m / sy m := fun m => by
    conv_lhs => rw [hr]
    rfl
  have hYm : ∀ m, Y m = ((jap2 m : ℝ) : ℂ) * (g m + ∑' k, qs k * c (m - k)) := fun m => by
    have : Y m = ((jap2 m : ℝ) : ℂ) * g m + ((jap2 m : ℝ) : ℂ) * ∑' k, qs k * c (m - k) := rfl
    rw [this]; ring
  have hsc : ∀ m, sy m * c m = Y m / ((jap2 m : ℝ) : ℂ) := fun m => by
    simp only [c]; rw [hrY]; have := hsy0 m; field_simp
  have hrn1 : ‖r‖ ≤ 1 := by
    refine hrn.trans ?_
    rw [mul_div_assoc]; linarith
  have hYn : ‖Y‖ ≤ 2 * Kc := by
    refine (norm_add_le _ _).trans ?_
    have h2 := MQ.le_opNorm r
    have h3 : ‖MQ‖ ≤ Kc := (mulQ_norm one_le_jap one_le_jap jap2_split qs hq1 hCE).trans hCEb
    have h4 : ‖MQ r‖ ≤ Kc :=
      h2.trans ((mul_le_mul h3 hrn1 (norm_nonneg _) hKc).trans (by rw [mul_one]))
    linarith
  have hSw : ∀ (x : L2) (d : (Fin 3 → ℤ) → ℂ), (∀ m, d m = x m / ((jap2 m : ℝ) : ℂ)) →
      Sw d = ENNReal.ofReal (‖x‖ ^ 2) := by
    intro x d hd
    rw [← Real.rpow_two, ← sumsq_lp]
    refine tsum_congr fun m => ?_
    rw [← wmul_enorm, hd, mul_div_cancel₀ _ (hjc m)]
  refine ⟨c, fun m => ?_, ?_, ?_⟩
  · rw [hsc, hYm, mul_div_cancel_left₀ _ (hjc m)]
  · rw [hSw r c fun m => rfl]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hrn 2)
  · rw [hSw Y _ hsc]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hYn 2)

/-- `(m,k) ↦ (k, m−k)`. -/
def shE (A : Type*) [AddCommGroup A] : A × A ≃ A × A where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.1 + z.2, z.1)
  left_inv z := by simp
  right_inv z := by simp

theorem shift_tsum {A : Type*} [AddCommGroup A] {G : A × A → ℂ} (hG : Summable G) :
    ∑' z, G z = ∑' m, ∑' k, G (k, m - k) := by
  rw [← (shE A).tsum_eq G]
  have h : Summable fun z => G (shE A z) := (shE A).summable_iff.mpr hG
  exact h.tsum_prod

theorem prod0 {A : Type*} [AddCommGroup A] {f1 f2 : A → ℂ} (a1 : Summable fun m => ‖f1 m‖)
    (a2 : Summable fun m => ‖f2 m‖) : (∑' k, f1 k) * (∑' n, f2 n) = ∑' m, ∑' k, f1 k * f2 (m - k) := by
  have h := shift_tsum (summable_mul_of_summable_norm a1 a2)
  exact (tsum_mul_tsum_of_summable_norm a1 a2).trans h

/-- Product of absolutely convergent series; the frequencies add. -/
theorem prod_series {A : Type*} [AddCommGroup A] {qs c : A → ℂ} (h1 : Summable fun m => ‖qs m‖)
    (h2 : Summable fun m => ‖c m‖) {e f g : A → ℂ} (he : ∀ m, ‖e m‖ = 1) (hf : ∀ m, ‖f m‖ = 1)
    (hef : ∀ k n, e k * f n = g (k + n)) :
    (∑' k, qs k * e k) * (∑' n, c n * f n) = ∑' m, (∑' k, qs k * c (m - k)) * g m := by
  have a1 : Summable fun k => ‖qs k * e k‖ := h1.congr fun k => by rw [norm_mul, he, mul_one]
  have a2 : Summable fun n => ‖c n * f n‖ := h2.congr fun k => by rw [norm_mul, hf, mul_one]
  refine (prod0 a1 a2).trans (tsum_congr fun m => ?_)
  rw [← tsum_mul_right]
  refine tsum_congr fun k => ?_
  have h : e k * f (m - k) = g m := by rw [hef, add_sub_cancel]
  rw [← h, mul_mul_mul_comm]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.cgo_coeff
#print axioms PaperVerify.IM8.prod_series
