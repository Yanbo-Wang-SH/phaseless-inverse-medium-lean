import PaperVerify.IM8ShellPair

/-!
# Exterior estimate A: integration by parts, Caccioppoli, interior Lipschitz estimate

`w ∈ C²(ℝ³)`, with `Δw + k²w = 0` and `|w| ≤ M` on the ball `B(x₀,r)`.
* `int_parts`: `∫Σ∂ᵢa ∂ᵢw = −∫aΔw` (`a ∈ C¹_c`);
* `cacc`: `∫_{B(x₀,3r/4)}|∇w|² ≤ CM²`;
* **`int_lip`**: `|w(x)−w(x′)| ≤ CM|x−x′|` and `‖∇w‖ ≤ CM` on `B(x₀,r/8)`, with `C` depending only on `r, k`.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace ContDiff Topology ComplexConjugate

namespace PaperVerify.IM8

local notation "eb" => bas E3

theorem eb_norm (i : Fin (Module.finrank ℝ E3)) : ‖bas E3 i‖ = 1 := (bas E3).orthonormal.1 i

theorem d_cont {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) (i) : Continuous fun x => fderiv ℝ w x (eb i) :=
  (hw.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem d_c1 {w : E3 → ℂ} (hw : ContDiff ℝ 2 w) (i) : ContDiff ℝ 1 fun x => fderiv ℝ w x (eb i) :=
  (hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem int_parts {a w : E3 → ℂ} (ha : ContDiff ℝ 1 a) (hac : HasCompactSupport a) (hw : ContDiff ℝ 2 w) :
    ∫ x, ∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i) = -∫ x, a x * Δ w x := by
  have hda : ∀ i, Continuous fun x => fderiv ℝ a x (eb i) := fun i =>
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdac : ∀ i, HasCompactSupport fun x => fderiv ℝ a x (eb i) := fun i =>
    (hac.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℂ => L (eb i)) (by simp)
  have i1 : ∀ i, Integrable fun x => fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i) := fun i =>
    ((hda i).mul (d_cont hw i)).integrable_of_hasCompactSupport (hdac i).mul_right
  have hdd : ∀ i, Continuous fun x => fderiv ℝ (fun y => fderiv ℝ w y (eb i)) x (eb i) := fun i =>
    ((d_c1 hw i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i2 : ∀ i, Integrable fun x => a x * fderiv ℝ (fun y => fderiv ℝ w y (eb i)) x (eb i) := fun i =>
    (ha.continuous.mul (hdd i)).integrable_of_hasCompactSupport hac.mul_right
  have i3 : ∀ i, Integrable fun x => a x * fderiv ℝ w x (eb i) := fun i =>
    (ha.continuous.mul (d_cont hw i)).integrable_of_hasCompactSupport hac.mul_right
  rw [integral_finsetSum _ fun i _ => i1 i]
  have e : ∀ i, ∫ x, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i) =
      -∫ x, a x * fderiv ℝ (fun y => fderiv ℝ w y (eb i)) x (eb i) := fun i => by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := (volume : Measure E3))
      (f := a) (g := fun y => fderiv ℝ w y (eb i)) (v := eb i) (i1 i) (i2 i) (i3 i)
      (fun x _ => ha.differentiable one_ne_zero x) (fun x _ => (d_c1 hw i).differentiable one_ne_zero x)
    rw [h, neg_neg]
  simp only [e]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => i2 i]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ∑ i, a x * fderiv ℝ (fun y => fderiv ℝ w y (eb i)) x (eb i) = a x * Δ w x
  rw [← Finset.mul_sum]
  congr 1
  rw [laplacian_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (fderiv_fderiv_apply_eq hw x (eb i) (eb i)).symm

theorem fd_conj {w : E3 → ℂ} {x : E3} (hw : DifferentiableAt ℝ w x) (v : E3) :
    fderiv ℝ (fun y => conj (w y)) x v = conj (fderiv ℝ w x v) := by
  have h : HasFDerivAt (fun y => conj (w y)) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ w x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hw.hasFDerivAt
  rw [h.fderiv]; rfl

theorem conj_c {n : WithTop ℕ∞} {w : E3 → ℂ} (hw : ContDiff ℝ n w) : ContDiff ℝ n fun y => conj (w y) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hw

/-- **Caccioppoli**. `χ` real, `C²_c`, supported in `S`; `Δw + k²w = 0` and `|w| ≤ M` on `S`. -/
theorem cacc {k M : ℝ} (hM : 0 ≤ M) {χ : E3 → ℝ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ) {w : E3 → ℂ}
    (hw : ContDiff ℝ 2 w) (h0 : ∀ x ∈ tsupport χ, Δ w x + (k : ℂ) ^ 2 * w x = 0)
    (hb : ∀ x ∈ tsupport χ, ‖w x‖ ≤ M) :
    ∫ x, χ x ^ 2 * ∑ i, ‖fderiv ℝ w x (eb i)‖ ^ 2 ≤
      M ^ 2 * ∫ x, (2 * k ^ 2 * χ x ^ 2 + 4 * ∑ i, (fderiv ℝ χ x (eb i)) ^ 2) := by
  have hdχ : ∀ i, Continuous fun x => fderiv ℝ χ x (eb i) := fun i =>
    (hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdχc : ∀ i, HasCompactSupport fun x => fderiv ℝ χ x (eb i) := fun i =>
    (hχc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℝ => L (eb i)) (by simp)
  set a : E3 → ℂ := fun x => ((χ x ^ 2 : ℝ) : ℂ) * conj (w x)
  have hχ2 : ContDiff ℝ 2 fun x => ((χ x ^ 2 : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (hχ.pow 2)
  have ha : ContDiff ℝ 1 a := (hχ2.mul (conj_c hw)).of_le (by norm_num)
  have hχ2c : HasCompactSupport fun x => ((χ x ^ 2 : ℝ) : ℂ) :=
    hχc.comp_left (g := fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) (by simp)
  have hac : HasCompactSupport a := hχ2c.mul_right
  have h := int_parts ha hac hw
  set G : E3 → ℝ := fun x => χ x ^ 2 * ∑ i, ‖fderiv ℝ w x (eb i)‖ ^ 2
  set P : E3 → ℝ := fun x => 2 * k ^ 2 * χ x ^ 2 + 4 * ∑ i, (fderiv ℝ χ x (eb i)) ^ 2
  have hGc : Continuous G := (hχ.continuous.pow 2).mul (continuous_finsetSum _ fun i _ => (d_cont hw i).norm.pow 2)
  have hGs : HasCompactSupport G := (hχc.comp_left (g := fun t : ℝ => t ^ 2) (by simp)).mul_right
  have hsq : Continuous fun x => ∑ i, (fderiv ℝ χ x (eb i)) ^ 2 :=
    continuous_finsetSum _ fun i _ => (hdχ i).pow 2
  have hPc : Continuous P := (continuous_const.mul (hχ.continuous.pow 2)).add (continuous_const.mul hsq)
  have hPs : HasCompactSupport P := by
    refine HasCompactSupport.intro hχc fun x hx => ?_
    have h1 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h2 : fderiv ℝ χ x = 0 := image_eq_zero_of_notMem_tsupport fun hh => hx (tsupport_fderiv_subset ℝ hh)
    simp only [P, h1, h2]; simp
  -- pointwise
  have hpt : ∀ x, G x ≤ (2 * ((∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i)) + a x * Δ w x).re) + M ^ 2 * P x := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hda : ∀ i, fderiv ℝ a x (eb i) = ((2 * χ x * fderiv ℝ χ x (eb i) : ℝ) : ℂ) * conj (w x) +
          ((χ x ^ 2 : ℝ) : ℂ) * conj (fderiv ℝ w x (eb i)) := by
        intro i
        have d1 : DifferentiableAt ℝ (fun y => ((χ y ^ 2 : ℝ) : ℂ)) x := (hχ2.differentiable (by norm_num)) x
        have d2 : DifferentiableAt ℝ (fun y => conj (w y)) x := ((conj_c hw).differentiable (by norm_num)) x
        have e1 : fderiv ℝ a x = ((χ x ^ 2 : ℝ) : ℂ) • fderiv ℝ (fun y => conj (w y)) x +
            conj (w x) • fderiv ℝ (fun y => ((χ y ^ 2 : ℝ) : ℂ)) x := fderiv_fun_mul d1 d2
        have e2 : fderiv ℝ (fun y => ((χ y ^ 2 : ℝ) : ℂ)) x (eb i) = ((2 * χ x * fderiv ℝ χ x (eb i) : ℝ) : ℂ) := by
          have d3 : HasFDerivAt χ (fderiv ℝ χ x) x := ((hχ.differentiable (by norm_num)) x).hasFDerivAt
          have d4 := Complex.ofRealCLM.hasFDerivAt.comp x (d3.pow 2)
          have d5 : HasFDerivAt (fun y => ((χ y ^ 2 : ℝ) : ℂ)) _ x := d4
          rw [d5.fderiv]; simp
        rw [e1, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, e2,
          fd_conj ((hw.differentiable (by norm_num)) x)]
        simp only [smul_eq_mul]; ring
      have hΔ : Δ w x = -((k : ℂ) ^ 2 * w x) := eq_neg_of_add_eq_zero_left (h0 x hx)
      have hre : ((∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i)) + a x * Δ w x).re =
          (∑ i, (χ x ^ 2 * ‖fderiv ℝ w x (eb i)‖ ^ 2 +
            2 * χ x * fderiv ℝ χ x (eb i) * (conj (w x) * fderiv ℝ w x (eb i)).re)) - k ^ 2 * χ x ^ 2 * ‖w x‖ ^ 2 := by
        have cm : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have e3 : a x * Δ w x = ((-(k ^ 2 * χ x ^ 2 * ‖w x‖ ^ 2) : ℝ) : ℂ) := by
          simp only [a]; rw [hΔ]
          have := cm (w x)
          push_cast at this ⊢
          linear_combination (-((χ x : ℂ) ^ 2 * (k : ℂ) ^ 2)) * this
        rw [Complex.add_re, e3, Complex.ofReal_re, Complex.re_sum, sub_eq_add_neg]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hda i]
        have e4 : (((2 * χ x * fderiv ℝ χ x (eb i) : ℝ) : ℂ) * conj (w x) +
            ((χ x ^ 2 : ℝ) : ℂ) * conj (fderiv ℝ w x (eb i))) * fderiv ℝ w x (eb i) =
            ((2 * χ x * fderiv ℝ χ x (eb i) : ℝ) : ℂ) * (conj (w x) * fderiv ℝ w x (eb i)) +
            ((χ x ^ 2 * ‖fderiv ℝ w x (eb i)‖ ^ 2 : ℝ) : ℂ) := by
          have := cm (fderiv ℝ w x (eb i))
          rw [Complex.ofReal_mul (χ x ^ 2)]
          linear_combination ((χ x ^ 2 : ℝ) : ℂ) * this
        rw [e4, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]; ring
      rw [hre]
      have hwx : ‖w x‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2
      have hi : ∀ i, χ x ^ 2 * ‖fderiv ℝ w x (eb i)‖ ^ 2 ≤ 2 * (χ x ^ 2 * ‖fderiv ℝ w x (eb i)‖ ^ 2 +
          2 * χ x * fderiv ℝ χ x (eb i) * (conj (w x) * fderiv ℝ w x (eb i)).re) +
          4 * (M ^ 2 * (fderiv ℝ χ x (eb i)) ^ 2) := by
        intro i
        set A := ‖fderiv ℝ w x (eb i)‖
        set c := χ x
        set d := fderiv ℝ χ x (eb i)
        set t := (conj (w x) * fderiv ℝ w x (eb i)).re
        have ht : |t| ≤ ‖w x‖ * A := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, RCLike.norm_conj])
        have h5 : -(|c * d| * (‖w x‖ * A)) ≤ c * d * t := by
          have := neg_abs_le (c * d * t)
          rw [abs_mul] at this
          exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ht (abs_nonneg _))) this
        have h6 : 4 * (|c * d| * (‖w x‖ * A)) ≤ c ^ 2 * A ^ 2 + 4 * (‖w x‖ ^ 2 * d ^ 2) := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|c| * A - 2 * (‖w x‖ * |d|)), sq_abs c, sq_abs d]
        nlinarith [mul_le_mul_of_nonneg_right hwx (sq_nonneg d)]
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hs
      simp only [G, P]
      nlinarith [mul_le_mul_of_nonneg_left hwx (by positivity : 0 ≤ k ^ 2 * χ x ^ 2)]
    · have h1 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hax : x ∉ tsupport a := fun hh => hx (by
        refine (closure_mono ?_ : tsupport a ⊆ tsupport χ) hh
        intro y hy
        rw [Function.mem_support] at hy ⊢
        intro h2; exact hy (by simp only [a, h2]; simp))
      have h2 : a x = 0 := image_eq_zero_of_notMem_tsupport hax
      have h3 : fderiv ℝ a x = 0 := image_eq_zero_of_notMem_tsupport fun hh => hax (tsupport_fderiv_subset ℝ hh)
      have hP0 : 0 ≤ P x := by simp only [P]; positivity
      simp only [G, h1, h2, h3]
      simp only [ContinuousLinearMap.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Complex.zero_re,
        mul_zero, zero_add]
      norm_num
      exact mul_nonneg (sq_nonneg M) hP0
  -- integration
  have hS1c : Continuous fun x => ∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i) :=
    continuous_finsetSum _ fun i _ => ((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (d_cont hw i)
  have hz : ∀ x, x ∉ tsupport a → a x = 0 ∧ fderiv ℝ a x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx,
      image_eq_zero_of_notMem_tsupport fun hh => hx (tsupport_fderiv_subset ℝ hh)⟩
  have hS1 : Integrable fun x => ∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i) :=
    hS1c.integrable_of_hasCompactSupport (HasCompactSupport.intro hac fun x hx => by
      simp only [(hz x hx).2]; simp)
  have hS2 : Integrable fun x => a x * Δ w x :=
    (ha.continuous.mul (IM3.continuous_laplacian_c hw)).integrable_of_hasCompactSupport hac.mul_right
  have hS : Integrable fun x => (∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i)) + a x * Δ w x := hS1.add hS2
  have hzero : ∫ x, ((∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i)) + a x * Δ w x).re = 0 := by
    have h7 := integral_re hS
    have h8 : ∫ x, ((∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i)) + a x * Δ w x) = 0 := by
      rw [integral_add hS1 hS2, h, neg_add_cancel]
    rw [h8] at h7
    simpa using h7
  have hPi : Integrable P := hPc.integrable_of_hasCompactSupport hPs
  have hSr : Integrable fun x => 2 * ((∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i)) + a x * Δ w x).re :=
    hS.re.const_mul 2
  have hmono := integral_mono (hGc.integrable_of_hasCompactSupport hGs) (hSr.add (hPi.const_mul (M ^ 2))) hpt
  refine hmono.trans (le_of_eq ?_)
  have e9 : ∫ x, ((fun x => 2 * ((∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i)) + a x * Δ w x).re) +
      fun x => M ^ 2 * P x) x = (∫ x, 2 * ((∑ i, fderiv ℝ a x (eb i) * fderiv ℝ w x (eb i)) + a x * Δ w x).re) +
      ∫ x, M ^ 2 * P x := integral_add hSr (hPi.const_mul (M ^ 2))
  refine e9.trans ?_
  rw [integral_const_mul, integral_const_mul, hzero, mul_zero, zero_add]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.int_parts
#print axioms PaperVerify.IM8.cacc
