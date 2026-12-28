import PaperVerify.IM8CoRot
import PaperVerify.IM8InBridge

/-!
# Azimuthal order of spherical harmonics

**`az_of_ae`**: `f(x) = ρ(x)Y(x/|x|)` with `ρ` bounded, measurable and rotation invariant, and `Y` a spherical
harmonic of degree `l ≤ m` ⇒ `f ∈ Az (rotZ (π/J)) D J m`.
Write `Y` as a polynomial in `u = y₀ + iy₁`, `ū`, `y₂`; under rotation by `α` the monomial `u^aū^by₂^c` is
multiplied by `e^{iα(a-b)}`, `|a-b| ≤ l`.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8

noncomputable def uvz (y : E3) : Fin 3 → ℂ := ![(y 0 : ℂ) + Complex.I * y 1, (y 0 : ℂ) - Complex.I * y 1, (y 2 : ℂ)]

noncomputable def Lf : Fin 3 → MvPolynomial (Fin 3) ℂ := ![MvPolynomial.C (1 / 2) * MvPolynomial.X 0 + MvPolynomial.C (1 / 2) * MvPolynomial.X 1,
  MvPolynomial.C (-(Complex.I / 2)) * MvPolynomial.X 0 + MvPolynomial.C (Complex.I / 2) * MvPolynomial.X 1, MvPolynomial.X 2]

theorem Lf_eval (y : E3) (i : Fin 3) : MvPolynomial.eval (uvz y) (Lf i) = (y i : ℂ) := by
  have hI := Complex.I_mul_I
  fin_cases i
  · simp [Lf, uvz]; ring
  · simp [Lf, uvz]; linear_combination (-(y 1 : ℂ)) * hI
  · simp [Lf, uvz]

theorem Lf_deg (i : Fin 3) : (Lf i).totalDegree ≤ 1 := by
  have h : ∀ (c : ℂ) (j : Fin 3), (MvPolynomial.C c * MvPolynomial.X j : MvPolynomial (Fin 3) ℂ).totalDegree ≤ 1 := fun c j => by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  fin_cases i
  · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (h _ _) (h _ _))
  · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (h _ _) (h _ _))
  · exact (MvPolynomial.totalDegree_X (R := ℂ) (2 : Fin 3)).le

theorem poly_uvz {l : ℕ} (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ l) : ∃ Q : MvPolynomial (Fin 3) ℂ, Q.totalDegree ≤ l ∧
    ∀ y : E3, ((MvPolynomial.eval (fun i => y i) P : ℝ) : ℂ) = MvPolynomial.eval (uvz y) Q := by
  refine ⟨∑ d ∈ P.support, MvPolynomial.C (P.coeff d : ℂ) * ∏ i, Lf i ^ d i, ?_, fun y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun d hd => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    have h1 := (MvPolynomial.le_totalDegree hd).trans hP
    rw [Finsupp.sum_fintype d (fun _ e => e) (by simp)] at h1
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) h1
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    calc d i * (Lf i).totalDegree ≤ d i * 1 := by gcongr; exact Lf_deg i
      _ = d i := mul_one _
  · rw [MvPolynomial.eval_eq' (fun i => y i) P, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, MvPolynomial.eval_C, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, Lf_eval]

theorem uvz_rot (α : ℝ) (y : E3) : uvz (rotFun α y) = ![Complex.exp (Complex.I * α) * uvz y 0, Complex.exp (-(Complex.I * α)) * uvz y 1, uvz y 2] := by
  have hI := Complex.I_mul_I
  have e1 : Complex.exp (Complex.I * α) = Real.cos α + Complex.I * Real.sin α := by rw [mul_comm, Complex.exp_mul_I]; push_cast; ring
  have e2 : Complex.exp (-(Complex.I * α)) = Real.cos α - Complex.I * Real.sin α := by
    rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  funext i
  fin_cases i
  · simp only [uvz, rotFun_0, rotFun_1, e1]; simp; linear_combination (-(Complex.sin α * (y 1 : ℂ))) * hI
  · simp only [uvz, rotFun_0, rotFun_1, e2]; simp; linear_combination (-(Complex.sin α * (y 1 : ℂ))) * hI
  · simp only [uvz, rotFun_2]; simp

theorem uvz_bd {y : E3} (hy : ‖y‖ ≤ 1) (i : Fin 3) : ‖uvz y i‖ ≤ 2 := by
  have h : ∀ j, |y j| ≤ 1 := fun j => (PiLp.norm_apply_le y j).trans hy
  have h0 : ‖(y 0 : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact h 0
  have h1 : ‖Complex.I * (y 1 : ℂ)‖ ≤ 1 := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact h 1
  have h2 : ‖(y 2 : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact h 2
  fin_cases i
  · exact (norm_add_le _ _).trans (by linarith)
  · exact (norm_sub_le _ _).trans (by linarith)
  · exact h2.trans (by norm_num)

theorem uvz_meas (i : Fin 3) : Measurable fun y : E3 => uvz y i := by
  have h : ∀ j, Measurable fun y : E3 => (y j : ℂ) := fun j => Complex.measurable_ofReal.comp (PiLp.continuous_apply 2 _ j).measurable
  fin_cases i
  · exact (h 0).add ((h 1).const_mul _)
  · exact (h 0).sub ((h 1).const_mul _)
  · exact h 2

/-- **Azimuthal order**. -/
theorem az_of_ae {D : ℝ} {J m l : ℕ} (hlm : l ≤ m) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ l) {ρ : E3 → ℝ} (hρm : Measurable ρ) {C : ℝ} (hρb : ∀ x, |ρ x| ≤ C)
    (hρi : ∀ x, ρ (rotFun (Real.pi / J) x) = ρ x) {f : XR D} (hf : (f : E3 → ℂ) =ᵐ[muR D] fun x => ((ρ x * MvPolynomial.eval (fun i => (‖x‖⁻¹ • x) i) P : ℝ) : ℂ)) :
    f ∈ Az (rotZ (Real.pi / J)) D J m := by
  classical
  obtain ⟨Q, hQ, hQe⟩ := poly_uvz P hP
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hρb 0)
  obtain ⟨g, hg⟩ : ∃ g : (Fin 3 →₀ ℕ) → E3 → ℂ, g = fun d x => (ρ x : ℂ) * (Q.coeff d * ∏ i, uvz (‖x‖⁻¹ • x) i ^ d i) := ⟨_, rfl⟩
  have hun : ∀ x : E3, ‖‖x‖⁻¹ • x‖ ≤ 1 := fun x => by
    rw [norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hsm : Measurable fun x : E3 => ‖x‖⁻¹ • x := measurable_norm.inv.smul measurable_id
  have hgm : ∀ d, Measurable (g d) := fun d => by
    rw [hg]
    exact (Complex.measurable_ofReal.comp hρm).mul ((Finset.measurable_prod _ fun i _ => ((uvz_meas i).comp hsm).pow_const _).const_mul _)
  have hgb : ∀ d, ∃ B : ℝ, ∀ x, ‖g d x‖ ≤ B := fun d => by
    refine ⟨C * (‖Q.coeff d‖ * ∏ i, 2 ^ d i), fun x => ?_⟩
    rw [hg]; dsimp only
    rw [norm_mul, norm_mul, norm_prod, Complex.norm_real]
    gcongr with i _
    · exact hρb x
    · rw [norm_pow]; gcongr; exact uvz_bd (hun x) i
  have hgL : ∀ d, MemLp (g d) 2 (muR D) := fun d => by
    obtain ⟨B, hB⟩ := hgb d
    exact MemLp.of_bound (hgm d).aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  -- `f = Σ_d g_d`
  have hsum : f = ∑ d ∈ Q.support, (hgL d).toLp (g d) := by
    apply Lp.ext
    have h1 : ∀ᵐ x ∂(muR D), ∀ d ∈ Q.support, ((hgL d).toLp (g d) : E3 → ℂ) x = g d x := (ae_ball_iff Q.support.countable_toSet).mpr fun d _ => MemLp.coeFn_toLp (hgL d)
    filter_upwards [hf, Lp.coeFn_finsetSum Q.support (fun d => (hgL d).toLp (g d)), h1] with x a1 a2 a3
    rw [a1, a2, Finset.sum_apply, Finset.sum_congr rfl fun d hd => a3 d hd]
    rw [Complex.ofReal_mul, hQe, MvPolynomial.eval_eq', Finset.mul_sum, hg]
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hdl : d 0 + d 1 + d 2 ≤ l := by
    have h1 := (MvPolynomial.le_totalDegree hd).trans hQ
    rw [Finsupp.sum_fintype d (fun _ e => e) (by simp), Fin.sum_univ_three] at h1; exact h1
  refine Az_mem (j := (d 0 : ℤ) - d 1) (by rw [abs_le]; constructor <;> omega) ?_
  apply Lp.ext
  filter_upwards [Uo_ae (rotZ (Real.pi / J)) ((hgL d).toLp (g d)), ae_iso (rotZ (Real.pi / J)) (MemLp.coeFn_toLp (hgL d)), MemLp.coeFn_toLp (hgL d),
    Lp.coeFn_smul (Complex.exp (Complex.I * (Real.pi * (((d 0 : ℤ) - d 1 : ℤ) : ℂ) / J))) ((hgL d).toLp (g d))] with x a1 a2 a3 a4
  rw [a1, a2, a4, Pi.smul_apply, a3, smul_eq_mul, hg]
  dsimp only
  rw [rotZ_apply, hρi]
  have e1 : ‖rotFun (Real.pi / J) x‖ = ‖x‖ := (rotLI (Real.pi / J)).norm_map x
  have e2 : ‖x‖⁻¹ • rotFun (Real.pi / J) x = rotFun (Real.pi / J) (‖x‖⁻¹ • x) := ((rotLI (Real.pi / J)).map_smul _ _).symm
  rw [e1, e2, uvz_rot, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have e3 : Complex.exp ((d 0 : ℕ) * (Complex.I * ((Real.pi / J : ℝ) : ℂ))) * Complex.exp ((d 1 : ℕ) * -(Complex.I * ((Real.pi / J : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (Real.pi * (((d 0 : ℤ) - d 1 : ℤ) : ℂ) / J)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← e3]; ring

/-- Truncated regular waves. -/
theorem az_wave {n : ℕ} {k D b : ℝ} (hb : b ≤ D) {J m : ℕ} (a : WI n) (ha : (a.1 : ℕ) ≤ m) : hv k b D a ∈ Az (rotZ (Real.pi / J)) D J m := by
  have hφ : ∀ x : E3, MvPolynomial.eval (fun i => x i) (phP a.1 a.2) = ph a.1 a.2 x := fun x => phP_eval _ _ x
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, ∀ t ∈ Icc (0 : ℝ) (|k| * |b|), |sbj a.1 t| ≤ Cb := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (sbj_continuous a.1).continuousOn (s := Icc (0 : ℝ) (|k| * |b|))
    exact ⟨C, hC⟩
  by_cases hk : 0 ≤ k
  · refine az_of_ae (l := a.1) ha (phP a.1 a.2) (phP_hom a.1 a.2).totalDegree_le
      (ρ := (ball (0 : E3) b).indicator fun x => (Real.sqrt (alSq a.1 k b))⁻¹ * sbj a.1 (k * ‖x‖)) ?_ (C := |(Real.sqrt (alSq a.1 k b))⁻¹| * |Cb|) (fun x => ?_) (fun x => ?_) ?_
    · exact (((sbj_continuous a.1).comp (continuous_const.mul continuous_norm)).measurable.const_mul _).indicator measurableSet_ball
    · by_cases hx : x ∈ ball (0 : E3) b
      · rw [indicator_of_mem hx, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [mem_ball_zero_iff] at hx
        refine (hCb (k * ‖x‖) ⟨mul_nonneg hk (norm_nonneg x), ?_⟩).trans (le_abs_self _)
        have := norm_nonneg x
        rw [abs_of_nonneg hk, abs_of_pos (by linarith : 0 < b)]; gcongr
      · rw [indicator_of_notMem hx, abs_zero]; positivity
    · have e1 : ‖rotFun (Real.pi / J) x‖ = ‖x‖ := (rotLI (Real.pi / J)).norm_map x
      have e2 : rotFun (Real.pi / J) x ∈ ball (0 : E3) b ↔ x ∈ ball (0 : E3) b := by rw [mem_ball_zero_iff, mem_ball_zero_iff, e1]
      by_cases hx : x ∈ ball (0 : E3) b
      · rw [indicator_of_mem hx, indicator_of_mem (e2.mpr hx), e1]
      · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (e2.mp h)]
    · filter_upwards [hv_ae k b D a] with x h1
      rw [h1, hfun]
      by_cases hx : x ∈ ball (0 : E3) b
      · rw [indicator_of_mem hx, indicator_of_mem hx, hφ, wav, mul_assoc]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  · -- `k < 0`: the same argument, with the bound taken on `[-|k||b|, 0]`
    obtain ⟨Cb', hCb'⟩ : ∃ Cb : ℝ, ∀ t ∈ Icc (-(|k| * |b|)) (0 : ℝ), |sbj a.1 t| ≤ Cb := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (sbj_continuous a.1).continuousOn (s := Icc (-(|k| * |b|)) (0 : ℝ))
      exact ⟨C, hC⟩
    push_neg at hk
    refine az_of_ae (l := a.1) ha (phP a.1 a.2) (phP_hom a.1 a.2).totalDegree_le
      (ρ := (ball (0 : E3) b).indicator fun x => (Real.sqrt (alSq a.1 k b))⁻¹ * sbj a.1 (k * ‖x‖)) ?_ (C := |(Real.sqrt (alSq a.1 k b))⁻¹| * |Cb'|) (fun x => ?_) (fun x => ?_) ?_
    · exact (((sbj_continuous a.1).comp (continuous_const.mul continuous_norm)).measurable.const_mul _).indicator measurableSet_ball
    · by_cases hx : x ∈ ball (0 : E3) b
      · rw [indicator_of_mem hx, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [mem_ball_zero_iff] at hx
        have h0 := norm_nonneg x
        refine (hCb' (k * ‖x‖) ⟨?_, by nlinarith⟩).trans (le_abs_self _)
        rw [abs_of_neg hk, abs_of_pos (by linarith : 0 < b)]; nlinarith
      · rw [indicator_of_notMem hx, abs_zero]; positivity
    · have e1 : ‖rotFun (Real.pi / J) x‖ = ‖x‖ := (rotLI (Real.pi / J)).norm_map x
      have e2 : rotFun (Real.pi / J) x ∈ ball (0 : E3) b ↔ x ∈ ball (0 : E3) b := by rw [mem_ball_zero_iff, mem_ball_zero_iff, e1]
      by_cases hx : x ∈ ball (0 : E3) b
      · rw [indicator_of_mem hx, indicator_of_mem (e2.mpr hx), e1]
      · rw [indicator_of_notMem hx, indicator_of_notMem fun h => hx (e2.mp h)]
    · filter_upwards [hv_ae k b D a] with x h1
      rw [h1, hfun]
      by_cases hx : x ∈ ball (0 : E3) b
      · rw [indicator_of_mem hx, indicator_of_mem hx, hφ, wav, mul_assoc]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.az_of_ae
#print axioms PaperVerify.IM8.az_wave
