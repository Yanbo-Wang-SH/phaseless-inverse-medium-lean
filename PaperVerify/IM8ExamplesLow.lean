import PaperVerify.IM8Examples

/-!
# lem:size: `‖ψcos(Nφ)‖_{H¹} ≥ cN`

* `rotZ α`: rotation about the `x₃` axis by the angle `α` (a linear isometric isomorphism); `rotZ_deriv`:
  `d/dα|₀ rotZ α x = Jx`;
* `om_rot`: `om(R_αx) = e^{iα}om(x)`; `EN_rot`: `ψ` axially symmetric ⇒ `E_N(R_αx) = e^{iNα}E_N(x)`;
* `QN_Jderiv`: `DQ_N(x)[Jx] = −N·Im E_N(x)`; `im_eq_rot`: `Im E_N(x) = Q_N(R_{−π/(2N)}x)`;
* `DN_one_ge`: `‖x‖ ≤ R` on the support ⇒ `∫‖Df(x)[Jx]‖² ≤ R²‖f‖²_{H¹}`;
* **`examples_lower`**: `(N²/2)∫ψ² ≤ R²‖Q_N‖²_{H¹}`, `N ≥ 1`.
-/

open MeasureTheory SchwartzMap LineDeriv
open scoped Real ContDiff RealInnerProductSpace

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

def Jz (x : R3) : R3 := !₂[-x 1, x 0, 0]
def Pz (x : R3) : R3 := !₂[x 0, x 1, 0]
def Zz (x : R3) : R3 := !₂[0, 0, x 2]

noncomputable def rotFun (α : ℝ) (x : R3) : R3 := Real.cos α • Pz x + Real.sin α • Jz x + Zz x

theorem rotFun_0 (α : ℝ) (x : R3) : rotFun α x 0 = Real.cos α * x 0 - Real.sin α * x 1 := by
  simp [rotFun, Pz, Jz, Zz]; ring
theorem rotFun_1 (α : ℝ) (x : R3) : rotFun α x 1 = Real.cos α * x 1 + Real.sin α * x 0 := by
  simp [rotFun, Pz, Jz, Zz]
theorem rotFun_2 (α : ℝ) (x : R3) : rotFun α x 2 = x 2 := by
  simp [rotFun, Pz, Jz, Zz]

theorem rot_rho2 (α : ℝ) (x : R3) : rho2 (rotFun α x) = rho2 x := by
  unfold rho2; rw [rotFun_0, rotFun_1]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq α

noncomputable def rotLI (α : ℝ) : R3 →ₗᵢ[ℝ] R3 where
  toFun := rotFun α
  map_add' x y := by
    ext i; fin_cases i <;> simp [rotFun, Pz, Jz, Zz] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [rotFun, Pz, Jz, Zz] <;> ring
  norm_map' x := by
    show ‖rotFun α x‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    have h := rot_rho2 α x
    unfold rho2 at h
    rw [h, rotFun_2]

noncomputable def rotZ (α : ℝ) : R3 ≃ₗᵢ[ℝ] R3 := (rotLI α).toLinearIsometryEquiv rfl

theorem rotZ_apply (α : ℝ) (x : R3) : rotZ α x = rotFun α x := rfl

theorem rotFun_zero (x : R3) : rotFun 0 x = x := by
  ext i; fin_cases i <;> simp [rotFun, Pz, Jz, Zz]

theorem rotZ_deriv (x : R3) : HasDerivAt (fun α => rotFun α x) (Jz x) 0 := by
  have h1 := (Real.hasDerivAt_cos 0).smul_const (Pz x)
  have h2 := (Real.hasDerivAt_sin 0).smul_const (Jz x)
  have h := (h1.add h2).add_const (Zz x)
  simpa [rotFun] using h

theorem om_rot (c α : ℝ) (x : R3) : om c (rotFun α x) = Complex.exp (α * Complex.I) * om c x := by
  have hd : den c (rotFun α x) = den c x := by unfold den; rw [rot_rho2]
  unfold om
  rw [hd, rotFun_0, rotFun_1, Complex.exp_mul_I]
  push_cast
  linear_combination (-((den c x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * Complex.sin α * x 1) * Complex.I_sq

variable {ψ : R3 → ℝ} {c : ℝ}

theorem EN_rot (hax : ∀ α x, ψ (rotFun α x) = ψ x) (N : ℕ) (α : ℝ) (x : R3) :
    ENf ψ c N (rotFun α x) = Complex.exp ((N * α : ℝ) * Complex.I) * ENf ψ c N x := by
  unfold ENf
  rw [hax, om_rot, mul_pow, ← Complex.exp_nat_mul]
  rw [show (N : ℂ) * (α * Complex.I) = ((N * α : ℝ) : ℂ) * Complex.I by push_cast; ring]
  ring

theorem QN_Jderiv (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c)
    (hax : ∀ α x, ψ (rotFun α x) = ψ x) (N : ℕ) (x : R3) :
    fderiv ℝ (QN hψ hs hc N) x (Jz x) = ((-(N * (ENf ψ c N x).im) : ℝ) : ℂ) := by
  have h1 : HasDerivAt (fun α : ℝ => QN hψ hs hc N (rotFun α x))
      (fderiv ℝ (QN hψ hs hc N) x (Jz x)) 0 := by
    have hf : HasFDerivAt (QN hψ hs hc N) (fderiv ℝ (QN hψ hs hc N) x) (rotFun 0 x) := by
      rw [rotFun_zero]; exact (QN hψ hs hc N).hasFDerivAt x
    exact hf.comp_hasDerivAt (0 : ℝ) (rotZ_deriv x)
  have h2 : HasDerivAt (fun α : ℝ => QN hψ hs hc N (rotFun α x))
      (reC (((N : ℝ) : ℂ) * Complex.I * ENf ψ c N x)) 0 := by
    have hfun : (fun α : ℝ => QN hψ hs hc N (rotFun α x)) =
        fun α => reC (Complex.exp ((N * α : ℝ) * Complex.I) * ENf ψ c N x) := by
      funext α
      show reC (ENf ψ c N (rotFun α x)) = _
      rw [EN_rot hax]
    rw [hfun]
    have e1 : HasDerivAt (fun α : ℝ => ((N * α : ℝ) : ℂ) * Complex.I)
        (((N : ℝ) : ℂ) * Complex.I) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ)).ofReal_comp.mul_const Complex.I
      simpa using this
    have e2 := (e1.cexp).mul_const (ENf ψ c N x)
    have e3 := reC.hasFDerivAt.comp_hasDerivAt (0 : ℝ) e2
    refine HasDerivAt.congr_deriv e3 ?_
    congr 1
    simp
  rw [h1.unique h2, reC_apply]
  congr 1
  simp [Complex.mul_re]

theorem im_eq_rot (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c)
    (hax : ∀ α x, ψ (rotFun α x) = ψ x) {N : ℕ} (hN : 1 ≤ N) (x : R3) :
    QN hψ hs hc N (rotFun (-(π / 2) / N) x) = ((ENf ψ c N x).im : ℂ) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  show reC (ENf ψ c N (rotFun (-(π / 2) / N) x)) = _
  rw [EN_rot hax, show (N : ℝ) * (-(π / 2) / N) = -(π / 2) by field_simp, reC_apply]
  have : Complex.exp (((-(π / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp
  rw [this]; congr 1; simp [Complex.mul_re]

theorem apply_sq_le (T : R3 →L[ℝ] ℂ) (v : R3) :
    ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 * ∑ i, ‖T (stdOrthonormalBasis ℝ R3 i)‖ ^ 2 := by
  set b := stdOrthonormalBasis ℝ R3
  have h1 : ‖T v‖ ≤ ∑ i, ‖⟪b i, v⟫‖ * ‖T (b i)‖ := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [map_smul, norm_smul, b.repr_apply_apply]
  calc ‖T v‖ ^ 2 ≤ (∑ i, ‖⟪b i, v⟫‖ * ‖T (b i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, ‖⟪b i, v⟫‖ ^ 2) * ∑ i, ‖T (b i)‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [b.sum_sq_norm_inner_right]

theorem Jz_norm_le (x : R3) : ‖Jz x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  have h0 : Jz x 0 = -x 1 := by simp [Jz]
  have h1 : Jz x 1 = x 0 := by simp [Jz]
  have h2 : Jz x 2 = 0 := by simp [Jz]
  rw [h0, h1, h2]; nlinarith [sq_nonneg (x 2)]

theorem rot_integral {g : R3 → ℝ} (hg : Integrable g) (e : R3 ≃ₗᵢ[ℝ] R3) :
    Integrable (fun x => g (e x)) ∧ ∫ x, g (e x) = ∫ x, g x := by
  have hm : MeasurePreserving e volume volume := e.measurePreserving
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  exact ⟨(hm.integrable_comp_emb he).mpr hg, hm.integral_comp he g⟩

theorem im_sq_rot (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c)
    (hax : ∀ α x, ψ (rotFun α x) = ψ x) {N : ℕ} (hN : 1 ≤ N) (x : R3) :
    (ENf ψ c N x).im ^ 2 = ‖QN hψ hs hc N (rotZ (-(π / 2) / N) x)‖ ^ 2 := by
  have h : QN hψ hs hc N (rotZ (-(π / 2) / N) x) = ((ENf ψ c N x).im : ℂ) :=
    im_eq_rot hψ hs hc hax hN x
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem im_sq_integral (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c)
    (hax : ∀ α x, ψ (rotFun α x) = ψ x) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun x => (ENf ψ c N x).im ^ 2) ∧
      ∫ x, (ENf ψ c N x).im ^ 2 = ∫ x, ‖QN hψ hs hc N x‖ ^ 2 := by
  have h := rot_integral (sq_integrable (QN hψ hs hc N)) (rotZ (-(π / 2) / N))
  have hf : (fun x => (ENf ψ c N x).im ^ 2) =
      fun x => ‖QN hψ hs hc N (rotZ (-(π / 2) / N) x)‖ ^ 2 :=
    funext fun x => im_sq_rot hψ hs hc hax hN x
  rw [hf]; exact h

/-- **`H¹` lower bound**. -/
theorem examples_lower (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c)
    (hax : ∀ α x, ψ (rotFun α x) = ψ x) (hsupp : ∀ x, ψ x ≠ 0 → c ≤ rho2 x)
    {R : ℝ} (hR : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ R) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ 2 / 2 * ∫ x, ψ x ^ 2 ≤ R ^ 2 * hsq 1 (QN hψ hs hc N) := by
  set Q := QN hψ hs hc N
  set E := ENf ψ c N
  have hQ2 : Integrable (fun x => ‖Q x‖ ^ 2) := sq_integrable Q
  have hQre : ∀ x, ‖Q x‖ ^ 2 = (E x).re ^ 2 := fun x => by
    show ‖((E x).re : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨hImi, hIeq⟩ := im_sq_integral hψ hs hc hax hN
  -- `Q² + (Im E)² = ψ²`
  have hsum : ∀ x, ‖Q x‖ ^ 2 + (E x).im ^ 2 = ψ x ^ 2 := by
    intro x
    have h1 : (E x).re ^ 2 + (E x).im ^ 2 = ‖E x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hQre, h1]
    show ‖(ψ x : ℂ) * om c x ^ N‖ ^ 2 = _
    by_cases hx : ψ x = 0
    · simp [hx]
    · rw [norm_mul, norm_pow, om_norm_one hc (hsupp x hx), one_pow, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
  have hhalf : ∫ x, (E x).im ^ 2 = (∫ x, ψ x ^ 2) / 2 := by
    have : ∫ x, ψ x ^ 2 = (∫ x, ‖Q x‖ ^ 2) + ∫ x, (E x).im ^ 2 := by
      rw [← integral_add hQ2 hImi]; exact integral_congr_ae (Filter.Eventually.of_forall
        fun x => (hsum x).symm)
    rw [hIeq] at this ⊢; linarith
  -- angular derivative
  have hpt : ∀ x, (N : ℝ) ^ 2 * (E x).im ^ 2 ≤
      R ^ 2 * ∑ i, ‖(∂_{stdOrthonormalBasis ℝ R3 i} Q : 𝓢(R3, ℂ)) x‖ ^ 2 := by
    intro x
    have hJ := QN_Jderiv hψ hs hc hax N x
    have hn : ‖fderiv ℝ Q x (Jz x)‖ ^ 2 = (N : ℝ) ^ 2 * (E x).im ^ 2 := by
      rw [show fderiv ℝ Q x (Jz x) = _ from hJ, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    by_cases hx : ψ x = 0
    · have : (E x).im = 0 := by simp [E, ENf, hx]
      rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    · rw [← hn]
      refine (apply_sq_le _ _).trans (mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun i _ => sq_nonneg _))
      exact pow_le_pow_left₀ (norm_nonneg _) ((Jz_norm_le x).trans (hR x hx)) 2
  have hdi : ∀ i, Integrable
      (fun x => ‖(∂_{stdOrthonormalBasis ℝ R3 i} Q : 𝓢(R3, ℂ)) x‖ ^ 2) := fun i =>
    sq_integrable _
  have hDN : ∑ i, ∫ x, ‖(∂_{stdOrthonormalBasis ℝ R3 i} Q : 𝓢(R3, ℂ)) x‖ ^ 2 ≤ hsq 1 Q := by
    rw [hsq_eq_DN]
    simp only [DN]
    have : 0 ≤ ∫ x, ‖Q x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    linarith
  calc (N : ℝ) ^ 2 / 2 * ∫ x, ψ x ^ 2 = ∫ x, (N : ℝ) ^ 2 * (E x).im ^ 2 := by
        rw [integral_const_mul, hhalf]; ring
    _ ≤ ∫ x, R ^ 2 * ∑ i, ‖(∂_{stdOrthonormalBasis ℝ R3 i} Q : 𝓢(R3, ℂ)) x‖ ^ 2 :=
        integral_mono (hImi.const_mul _)
          ((integrable_finsetSum _ fun i _ => hdi i).const_mul _) hpt
    _ = R ^ 2 * ∑ i, ∫ x, ‖(∂_{stdOrthonormalBasis ℝ R3 i} Q : 𝓢(R3, ℂ)) x‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hdi i]
    _ ≤ R ^ 2 * hsq 1 Q := mul_le_mul_of_nonneg_left hDN (sq_nonneg R)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.QN_Jderiv
#print axioms PaperVerify.IM8.examples_lower
