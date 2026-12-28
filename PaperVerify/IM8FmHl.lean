import PaperVerify.IM8FmWave
import PaperVerify.IM8ColNear
import PaperVerify.IM8FhRad
import PaperVerify.IM8TrGeo

/-!
# Finite model: `SHm l = Hl l` and the holomorphic extension of the regular wave columns

* `hom_poly_ex`: a smooth function homogeneous of degree `m` is a homogeneous polynomial of degree `m`;
* **`SHm_eq_Hl`**: the two spaces of spherical harmonics coincide;
* `hcC k D a ζ`: the entire extension to `ℂ³` of the columns of `H` (`D = R`) and `H_b` (`D = b`); `hcC_real`;
* **`hcC_bound`**: `ζ` in the `δ`-neighbourhood of a point of the real sphere of radius `r₀` (`δ ≤ r₀/100`) ⇒
  `|hcC|² ≤ (64/9)(2l+3)((r₀+7δ)/D)^{2l}D^{-3}·(l+1)³/(4π)·e^{128lδ/r₀}`.
-/

open MeasureTheory Metric Set
open PaperVerify.IM3

namespace PaperVerify.IM8

theorem hom_poly_ex {m : ℕ} {p : E3 → ℝ} (hp : Hom m p) :
    ∃ P : MvPolynomial (Fin 3) ℝ, P.IsHomogeneous m ∧ ∀ x : E3, MvPolynomial.eval (fun i => x i) P = p x := by
  set q : ContinuousMultilinearMap ℝ (fun _ : Fin m => E3) ℝ := iteratedFDeriv ℝ m p 0 with hq
  have key : ∀ x : E3, (m.factorial : ℝ) * p x = q fun _ => x := by
    intro x
    set L : ℝ →L[ℝ] E3 := ContinuousLinearMap.toSpanSingleton ℝ x with hL
    have h1 := L.iteratedFDeriv_comp_right (n := (m : WithTop ℕ∞)) (contDiff_infty.1 hp.1 m) 0 le_rfl
    have h2 : p ∘ L = fun t : ℝ => t ^ m * p x := by funext t; simp [hL, hp.2]
    have h3 : iteratedDeriv m (p ∘ L) 0 = q fun _ => x := by
      rw [iteratedDeriv_eq_iteratedFDeriv, h1]
      simp [hL, hq]
    rw [← h3, h2]
    have h4 : iteratedDeriv m (fun t : ℝ => t ^ m * p x) 0 = iteratedDeriv m (fun t : ℝ => t ^ m) 0 * p x := by
      have : (fun t : ℝ => t ^ m * p x) = fun t => p x * t ^ m := by funext t; ring
      rw [this, iteratedDeriv_const_mul_field]; ring
    rw [h4, iteratedDeriv_fun_pow_zero]; simp
  have hf : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  refine ⟨MvPolynomial.C ((m.factorial : ℝ)⁻¹) * ∑ r : Fin m → Fin 3,
      MvPolynomial.C (q (fun i => EuclideanSpace.single (r i) (1 : ℝ))) * ∏ i, MvPolynomial.X (r i), ?_, fun x => ?_⟩
  · have h1 : ∀ r : Fin m → Fin 3, (MvPolynomial.C (q (fun i => EuclideanSpace.single (r i) (1 : ℝ))) *
        ∏ i, (MvPolynomial.X (r i) : MvPolynomial (Fin 3) ℝ)).IsHomogeneous m := by
      intro r
      have h2 := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i : Fin m => (MvPolynomial.X (r i) : MvPolynomial (Fin 3) ℝ)) (fun _ => 1)
        fun i _ => MvPolynomial.isHomogeneous_X ℝ (r i)
      have h3 := (MvPolynomial.isHomogeneous_C (Fin 3) (q (fun i => EuclideanSpace.single (r i) (1 : ℝ)))).mul h2
      simpa using h3
    have h4 := (MvPolynomial.isHomogeneous_C (Fin 3) ((m.factorial : ℝ)⁻¹)).mul
      (MvPolynomial.IsHomogeneous.sum Finset.univ _ m fun r _ => h1 r)
    simpa using h4
  · have hx : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
      simp
    have h5 : q (fun _ => x) = ∑ r : Fin m → Fin 3, (∏ i, x (r i)) * q (fun i => EuclideanSpace.single (r i) (1 : ℝ)) := by
      conv_lhs => rw [hx]
      have h6 := q.toMultilinearMap.map_sum (fun (_ : Fin m) (j : Fin 3) => x j • EuclideanSpace.single j (1 : ℝ))
      refine h6.trans (Finset.sum_congr rfl fun r _ => ?_)
      exact q.toMultilinearMap.map_smul_univ (fun i => x (r i)) fun i => EuclideanSpace.single (r i) (1 : ℝ)
    have h7 := key x
    rw [h5] at h7
    simp only [map_mul, map_sum, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [inv_mul_eq_iff_eq_mul₀ hf, h7]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- On the sphere, a polynomial of degree `≤ l` is a sum of elements of `SHm j` (`j ≤ l`). -/
theorem poly_mem_sup (l : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ l) :
    polyFun P ∈ Submodule.span ℝ {f : S2 → ℝ | ∃ j ≤ l, f ∈ SHm j} := by
  have e : polyFun P = ∑ j ∈ Finset.range (P.totalDegree + 1), polyFun (MvPolynomial.homogeneousComponent j P) := by
    funext η
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    simp [polyFun]
  rw [e]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj' : j ≤ l := by have := Finset.mem_range.mp hj; omega
  set Q := MvPolynomial.homogeneousComponent j P with hQ
  have hQh : Q.IsHomogeneous j := MvPolynomial.homogeneousComponent_isHomogeneous j P
  set g : E3 → ℝ := fun x => MvPolynomial.eval (fun i => x i) Q with hg
  have hsm : ContDiff ℝ ⊤ g := by
    have : g = fun x : E3 => ∑ d ∈ Q.support, Q.coeff d * ∏ i, x i ^ d i := by
      funext x; exact MvPolynomial.eval_eq' _ _
    rw [this]
    refine ContDiff.sum fun d _ => contDiff_const.mul (contDiff_prod fun i _ => ContDiff.pow ?_ _)
    exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  have hhom : Hom j g := by
    refine ⟨hsm.of_le le_top, fun t x => ?_⟩
    simp only [hg, MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg : ∑ i, d i = j := by
      have h0 := hQh (MvPolynomial.mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h0
      simpa using h0
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    ring
  have h1 := homog_mem_Q j g hhom
  have h2 : ∀ u ∈ PaperVerify.IM3.Q j, res u ∈ Submodule.span ℝ {f : S2 → ℝ | ∃ j ≤ l, f ∈ SHm j} := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
        obtain ⟨i, m, h, hh, hm, rfl⟩ := hu
        refine Submodule.subset_span ⟨m, by omega, h, hh, ?_⟩
        funext η
        simp [res, pw, norm_S2]
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul c u _ hu => exact Submodule.smul_mem _ c hu
  exact h2 g h1

theorem SHm_orth {j l : ℕ} (h : j ≠ l) {f g : S2 → ℝ} (hf : f ∈ SHm j) (hg : g ∈ SHm l) : ∫ x, f x * g x ∂sigma2 = 0 := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact SH_orth h hp hq

theorem SHm_eq_Hl (l : ℕ) : SHm l = Hl l := by
  apply le_antisymm
  · intro f hf
    refine ⟨by obtain ⟨p, hp, rfl⟩ := hf; exact hom_poly hp.1, fun u hu => ?_⟩
    have hfc := SHm_cont l f hf
    have key : ∀ v ∈ Submodule.span ℝ {f : S2 → ℝ | ∃ j < l, f ∈ SHm j}, Continuous v ∧ ∫ x, f x * v x ∂sigma2 = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv => obtain ⟨j, hj, hv⟩ := hv; exact ⟨SHm_cont j v hv, SHm_orth hj.ne' hf hv⟩
      | zero => exact ⟨continuous_const, by simp⟩
      | add u v _ _ hu hv =>
          refine ⟨hu.1.add hv.1, ?_⟩
          have : (fun x => f x * (u + v) x) = fun x => f x * u x + f x * v x := by funext x; simp [mul_add]
          rw [this, integral_add (μ := sigma2) (f := fun x => f x * u x) (g := fun x => f x * v x) (by exact integrable_S2 (hfc.mul hu.1)) (by exact integrable_S2 (hfc.mul hv.1)), hu.2, hv.2, add_zero]
      | smul c u _ hu =>
          refine ⟨hu.1.const_smul c, ?_⟩
          have : (fun x => f x * (c • u) x) = fun x => c * (f x * u x) := by funext x; simp; ring
          rw [this, integral_const_mul, hu.2, mul_zero]
    refine (key u ?_).2
    have h2 : Plow l ≤ Submodule.span ℝ {f : S2 → ℝ | ∃ j < l, f ∈ SHm j} := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨P, hP, rfl⟩
      have h3 := poly_mem_sup (l - 1) P (by omega)
      refine Submodule.span_mono ?_ h3
      rintro v ⟨j, hj, hv⟩
      exact ⟨j, by omega, hv⟩
    exact h2 hu
  · intro f hf
    have h1 : Pspan l ≤ Submodule.span ℝ {f : S2 → ℝ | ∃ j < l, f ∈ SHm j} ⊔ SHm l := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨P, hP, rfl⟩
      have h3 := poly_mem_sup l P hP
      refine (Submodule.span_le.mpr ?_ : Submodule.span ℝ {f : S2 → ℝ | ∃ j ≤ l, f ∈ SHm j} ≤ _) h3
      rintro v ⟨j, hj, hv⟩
      rcases hj.lt_or_eq with h | h
      · exact (le_sup_left : _ ≤ Submodule.span ℝ {f : S2 → ℝ | ∃ j < l, f ∈ SHm j} ⊔ SHm l) (Submodule.subset_span ⟨j, h, hv⟩)
      · subst h; exact (le_sup_right : SHm j ≤ _) hv
    obtain ⟨u, hu, g, hg, hug⟩ := Submodule.mem_sup.mp (h1 hf.1)
    have hulow : u ∈ Plow l := by
      refine (Submodule.span_le.mpr ?_ : Submodule.span ℝ {f : S2 → ℝ | ∃ j < l, f ∈ SHm j} ≤ Plow l) hu
      rintro v ⟨j, hj, p, hp, rfl⟩
      obtain ⟨P, hP, hPe⟩ := hom_poly_ex hp.1
      refine Submodule.subset_span ⟨P, lt_of_le_of_lt hP.totalDegree_le hj, ?_⟩
      funext η; exact hPe _
    have huc : Continuous u := Plow_cont l u hulow
    have hgc := SHm_cont l g hg
    have h5 := hf.2 u hulow
    -- `u ⟂ g`
    have h6 : ∫ x, g x * u x ∂sigma2 = 0 := by
      have key : ∀ v ∈ Submodule.span ℝ {f : S2 → ℝ | ∃ j < l, f ∈ SHm j}, Continuous v ∧ ∫ x, g x * v x ∂sigma2 = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv => obtain ⟨j, hj, hv⟩ := hv; exact ⟨SHm_cont j v hv, SHm_orth hj.ne' hg hv⟩
        | zero => exact ⟨continuous_const, by simp⟩
        | add u v _ _ hu hv =>
            refine ⟨hu.1.add hv.1, ?_⟩
            have : (fun x => g x * (u + v) x) = fun x => g x * u x + g x * v x := by funext x; simp [mul_add]
            rw [this, integral_add (μ := sigma2) (f := fun x => g x * u x) (g := fun x => g x * v x) (by exact integrable_S2 (hgc.mul hu.1)) (by exact integrable_S2 (hgc.mul hv.1)), hu.2, hv.2, add_zero]
        | smul c u _ hu =>
            refine ⟨hu.1.const_smul c, ?_⟩
            have : (fun x => g x * (c • u) x) = fun x => c * (g x * u x) := by funext x; simp; ring
            rw [this, integral_const_mul, hu.2, mul_zero]
      exact (key u hu).2
    have h7 : ∫ x, u x * u x ∂sigma2 = 0 := by
      have e : (fun x => f x * u x) = fun x => u x * u x + g x * u x := by funext x; rw [← hug]; simp [add_mul]
      rw [e, integral_add (μ := sigma2) (f := fun x => u x * u x) (g := fun x => g x * u x) (by exact integrable_S2 (huc.mul huc)) (by exact integrable_S2 (hgc.mul huc)), h6, add_zero] at h5
      exact h5
    have hu0 : u = 0 := by
      haveI : Measure.IsOpenPosMeasure sigma2 := by unfold sigma2; infer_instance
      have h2 := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (u x)) (integrable_S2 (huc.mul huc))).mp h7
      have h3 : (fun x => u x * u x) = fun _ => 0 := (Continuous.ae_eq_iff_eq sigma2 (huc.mul huc) continuous_const).mp h2
      funext x; have := congrFun h3 x; simpa using this
    rw [← hug, hu0, zero_add]; exact hg

/-- The polynomial of `p_{l,i}`. -/
noncomputable def phP (l : ℕ) (i : Fin (dl l)) : MvPolynomial (Fin 3) ℝ := (hom_poly_ex (ph_SH l i).1).choose
theorem phP_hom (l : ℕ) (i : Fin (dl l)) : (phP l i).IsHomogeneous l := (hom_poly_ex (ph_SH l i).1).choose_spec.1
theorem phP_eval (l : ℕ) (i : Fin (dl l)) (x : E3) : MvPolynomial.eval (fun i => x i) (phP l i) = ph l i x :=
  (hom_poly_ex (ph_SH l i).1).choose_spec.2 x

variable {n : ℕ}

/-- Entire extension of the columns. -/
noncomputable def hcC (k D : ℝ) (a : WI n) (ζ : Fin 3 → ℂ) : ℂ :=
  (((Real.sqrt (alSq a.1 k D))⁻¹ : ℝ) : ℂ) *
    (gRad a.1 k (∑ i, ζ i * ζ i) * MvPolynomial.eval ζ (MvPolynomial.map Complex.ofRealHom (phP a.1 a.2)))

/-- Real-valued form of the columns (defined everywhere, without cutoff). -/
noncomputable def hx (k D : ℝ) (a : WI n) (x : E3) : ℝ := (Real.sqrt (alSq a.1 k D))⁻¹ * wav k a.1 (ph a.1 a.2) x

theorem sum_sq_cast (x : E3) : ∑ i, (x i : ℂ) * (x i : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; push_cast; ring

theorem phP_evalC (l : ℕ) (i : Fin (dl l)) (x : E3) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom (phP l i)) = (ph l i x : ℂ) := by
  rw [← phP_eval l i x, MvPolynomial.eval_map]
  have h := MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) (fun i => x i) (phP l i)
  rw [RingHom.comp_id] at h
  exact h.symm

theorem hcC_real (k D : ℝ) (a : WI n) (x : E3) : hcC k D a (fun i => (x i : ℂ)) = (hx k D a x : ℂ) := by
  have h1 := uc_eq_wav (k := k) a.1 (ph_SH a.1 a.2) x
  rw [uc] at h1
  rw [hcC, phP_evalC, sum_sq_cast, h1, hx, Complex.ofReal_mul]

theorem hcC_diff (k D : ℝ) (a : WI n) : Differentiable ℂ (hcC k D a) := by
  have h1 : Differentiable ℂ fun ζ : Fin 3 → ℂ => ∑ i, ζ i * ζ i := by fun_prop
  have h2 : Differentiable ℂ fun ζ : Fin 3 → ℂ => MvPolynomial.eval ζ (MvPolynomial.map Complex.ofRealHom (phP a.1 a.2)) := by
    have : (fun ζ : Fin 3 → ℂ => MvPolynomial.eval ζ (MvPolynomial.map Complex.ofRealHom (phP a.1 a.2))) =
        fun ζ => ∑ d ∈ (MvPolynomial.map Complex.ofRealHom (phP a.1 a.2)).support,
          (MvPolynomial.map Complex.ofRealHom (phP a.1 a.2)).coeff d * ∏ i, ζ i ^ d i := by
      funext ζ; exact MvPolynomial.eval_eq' _ _
    rw [this]
    fun_prop
  exact (((gRad_diff a.1 k).comp h1).mul h2).const_mul _

theorem fr_sum {u v : E3} : ∑ i, u i * v i = inner ℝ u v := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- Bound for the columns in a complex neighbourhood of a real sphere. -/
theorem hcC_bound {k D : ℝ} (hk : 0 < k) (hD : 0 < D) (hkD : k * D ≤ 1 / 2) (a : WI n) {x : E3} {δ : ℝ} (hx0 : x ≠ 0) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ‖x‖ / 100) (hkr : k * (‖x‖ + 7 * δ) ≤ 1) {ζ : Fin 3 → ℂ} (hζ : ∀ i, ‖ζ i - x i‖ ≤ δ) :
    ‖hcC k D a ζ‖ ^ 2 ≤ 64 / 9 * (2 * (a.1 : ℕ) + 3) * ((‖x‖ + 7 * δ) / D) ^ (2 * (a.1 : ℕ)) / D ^ 3 *
        ((((a.1 : ℕ) : ℝ) + 1) ^ 3 / (4 * Real.pi) * Real.exp (128 * (a.1 : ℕ) * (δ / ‖x‖))) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨m, e1, e2, hF, hxm, -⟩ := exists_frame3 hr rfl (rfl : ‖x‖ = ‖x‖)
  have hON : ON sigma2 (fun i => res (ph a.1 i)) := fun i j => by rw [Matrix.one_apply]; exact ph_ON a.1 i j
  have h := col_near (fun i => m i) (fun i => e1 i) (fun i => e2 i) (by rw [fr_sum]; exact hF.nn) (by rw [fr_sum]; exact hF.h11)
    (by rw [fr_sum]; exact hF.h22) (by rw [fr_sum]; exact hF.n1) (by rw [fr_sum]; exact hF.n2) (by rw [fr_sum]; exact hF.h12)
    a.1 (fun i => res (ph a.1 i)) hON (by rw [ph_span, SHm_eq_Hl]) a.2 (phP a.1 a.2) (phP_hom a.1 a.2)
    (by funext η; exact phP_eval a.1 a.2 η) (r₀ := ‖x‖) (δ := δ) hk hD hkD hr hδ0 hδ hkr ζ (fun i => by
      have e : (x i : ℂ) = (‖x‖ : ℂ) * (m i : ℂ) := by
        have : x i = ‖x‖ * m i := by conv_lhs => rw [hxm]
                                     rfl
        rw [this]; push_cast; ring
      rw [← e]; exact hζ i)
  refine le_trans (le_of_eq ?_) h
  have hal := alSq_pos a.1 hk hD hkD
  rw [hcC, norm_mul, mul_pow, Complex.norm_real, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hal.le]
  rw [div_eq_inv_mul]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.SHm_eq_Hl
#print axioms PaperVerify.IM8.hcC_real
#print axioms PaperVerify.IM8.hcC_bound
