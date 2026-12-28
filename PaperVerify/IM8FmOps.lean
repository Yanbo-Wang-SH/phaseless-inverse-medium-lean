import PaperVerify.IM8FmWave
import PaperVerify.IM8IntOp5
import PaperVerify.IM8Pairing
import PaperVerify.IM8Size
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Finite model 3: `G = V + iW`, `Λ_M(T) = tr(M HᵗTH)`, `H_bYH_bᵗ`

* `Sy hv`: the synthesis map `ℂ^ι → L²(B_R)` of the orthonormal columns (an isometry); `cong S A = S A S†` (the
  columns are real-valued functions, so `S† = Sᵗ`);
* `Vre`: the kernel `Re Φ`; `Wn = HΩHᵗ`, `Ω_l = k a_l(R)²`; `Gn = Vre + iWn`; **`Gn_norm`**: `‖G‖ ≤ C(k,R)`,
  independent of `n`;
* `LamM M T = Σ_{ab} M_{ab} ⟪h_b, T h_a⟫`, **`LamM_norm`**: `|M_{ab}| ≤ C_M` ⇒ `‖Λ_M‖ ≤ C_M (n+1)⁸`;
* `hYh`: `Y ↦ H_bYH_bᵗ`, **`hYh_norm`**: `≤ ‖Y‖_F`.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace PaperVerify.IM8

section synth
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- The synthesis map `c ↦ Σ c_i v_i`. -/
noncomputable def Sy {v : ι → X} (hv : Orthonormal ℂ v) : EuclideanSpace ℂ ι →ₗᵢ[ℂ] X where
  toFun c := ∑ i, c i • v i
  map_add' c d := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [mul_smul, Finset.smul_sum]
  norm_map' c := by
    have h1 : ‖∑ i, c i • v i‖ ^ 2 = ‖c‖ ^ 2 := by
      have h := hv.inner_sum (fun i => c i) (fun i => c i) Finset.univ
      rw [inner_self_eq_norm_sq_to_K] at h
      have h2 : ((‖∑ i, c i • v i‖ ^ 2 : ℝ) : ℂ) = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow]
        refine h.trans ?_
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [EuclideanSpace.norm_sq_eq]
      exact Complex.ofReal_injective h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

theorem Sy_apply {v : ι → X} (hv : Orthonormal ℂ v) (c : EuclideanSpace ℂ ι) : Sy hv c = ∑ i, c i • v i := rfl

variable [CompleteSpace X]

/-- `S A S†`. -/
noncomputable def cong {v : ι → X} (hv : Orthonormal ℂ v) (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : X →L[ℂ] X :=
  ((Sy hv).toContinuousLinearMap.comp A).comp (ContinuousLinearMap.adjoint (Sy hv).toContinuousLinearMap)

theorem cong_norm {v : ι → X} (hv : Orthonormal ℂ v) (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    ‖cong hv A‖ ≤ ‖A‖ := by
  have h1 : ‖(Sy hv).toContinuousLinearMap‖ ≤ 1 := (Sy hv).norm_toContinuousLinearMap_le
  have h2 : ‖ContinuousLinearMap.adjoint (Sy hv).toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact h1
  calc ‖cong hv A‖ ≤ ‖(Sy hv).toContinuousLinearMap‖ * ‖A‖ * ‖ContinuousLinearMap.adjoint (Sy hv).toContinuousLinearMap‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

/-- `(S A S†)f = Σ_i (A⟨v,f⟩)_i v_i`. -/
theorem cong_apply {v : ι → X} (hv : Orthonormal ℂ v) (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (f : X) :
    cong hv A f = ∑ i, (A (WithLp.toLp 2 fun j => inner ℂ (v j) f)) i • v i := by
  have h : ContinuousLinearMap.adjoint (Sy hv).toContinuousLinearMap f = WithLp.toLp 2 fun j => inner ℂ (v j) f := by
    refine ext_inner_left ℂ fun c => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (Sy hv c) f = _
    rw [Sy_apply, sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, RCLike.inner_apply]; ring
  change Sy hv (A (ContinuousLinearMap.adjoint (Sy hv).toContinuousLinearMap f)) = _
  rw [h, Sy_apply]

/-- A real matrix (in coordinates) acting on `ℂ^ι`. -/
noncomputable def mCLM (y : ι × ι → ℝ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.of fun i j => (y (i, j) : ℂ))

theorem mCLM_apply (y : ι × ι → ℝ) (c : EuclideanSpace ℂ ι) (i : ι) : mCLM y c i = ∑ j, (y (i, j) : ℂ) * c j := rfl

theorem mCLM_norm (y : EuclideanSpace ℝ (ι × ι)) : ‖mCLM (fun p => y p)‖ ≤ ‖y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mCLM_apply]
  calc ‖∑ j, (y (i, j) : ℂ) * c j‖ ^ 2 ≤ (∑ j, ‖y (i, j)‖ * ‖c j‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem diag_norm {om : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |om i| ≤ C) :
    ‖mCLM (fun p : ι × ι => if p.1 = p.2 then om p.1 else 0)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun c => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : mCLM (fun p : ι × ι => if p.1 = p.2 then om p.1 else 0) c i = (om i : ℂ) * c i := by
    rw [mCLM_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]; simp
  rw [e, norm_mul, mul_pow, Complex.norm_real]
  gcongr
  exact h i

end synth

/-- The kernel `Re Φ`. -/
noncomputable def Kre (k : ℝ) (p : E3 × E3) : ℂ := ((PhiK k p).re : ℂ)

theorem Kre_meas (k : ℝ) : StronglyMeasurable (Kre k) :=
  Complex.continuous_ofReal.comp_stronglyMeasurable (Complex.continuous_re.comp_stronglyMeasurable (PhiK_measurable k))

theorem Kre_fin (k R : ℝ) : ∫⁻ p, ‖Kre k p‖ₑ ^ (2 : ℝ) ∂(((volume : Measure E3).restrict (ball 0 R)).prod
    ((volume : Measure E3).restrict (ball 0 R))) ≠ ∞ := by
  refine ne_top_of_le_ne_top (PhiK_L2_fin k (D := ball (0 : E3) R) measurableSet_ball (R := R) le_rfl) ?_
  refine lintegral_mono fun p => ?_
  gcongr
  rw [Kre, enorm_le_iff_norm_le, Complex.norm_real]
  exact Complex.abs_re_le_norm _

/-- `V`. -/
noncomputable def Vre (k R : ℝ) : XR R →L[ℂ] XR R := Vop _ (Kre_meas k) (Kre_fin k R)

/-- Parameters of the regular waves: `0 < k`, `0 < b ≤ R`, `kR ≤ 1/2`. -/
structure FM where
  k : ℝ
  R : ℝ
  b : ℝ
  hk : 0 < k
  hb : 0 < b
  hbR : b ≤ R
  hkR : k * R ≤ 1 / 2

namespace FM
variable (F : FM) (n : ℕ)

theorem hR : 0 < F.R := F.hb.trans_le F.hbR
theorem hkb : F.k * F.b ≤ 1 / 2 := (mul_le_mul_of_nonneg_left F.hbR F.hk.le).trans F.hkR

/-- The columns of `H` and `H_b`. -/
noncomputable def h (a : WI n) : XR F.R := hv F.k F.R F.R a
noncomputable def hb' (a : WI n) : XR F.R := hv F.k F.b F.R a
theorem h_on : Orthonormal ℂ (F.h n) := hv_orthonormal F.hk F.hR le_rfl F.hkR
theorem hb_on : Orthonormal ℂ (F.hb' n) := hv_orthonormal F.hk F.hb F.hbR F.hkb

/-- `Ω_l = k ∫₀^R j_l(kt)² t² dt`. -/
noncomputable def Om (l : ℕ) : ℝ := F.k * alSq l F.k F.R

theorem alSq_le (l : ℕ) : alSq l F.k F.R ≤ 25 / 16 * F.R ^ 3 := by
  have hk := F.hk; have hR := F.hR
  refine (al_bounds l F.hk F.hR F.hkR).2.trans ?_
  have hf : (1 : ℝ) ≤ (Nat.doubleFactorial (2 * l + 1) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have h1 : (F.k * F.R) ^ (2 * l) ≤ 1 := pow_le_one₀ (by positivity) (F.hkR.trans (by norm_num))
  have h2 : F.k ^ (2 * l) / (Nat.doubleFactorial (2 * l + 1) : ℝ) ^ 2 ≤ F.k ^ (2 * l) :=
    div_le_self (by positivity) (one_le_pow₀ hf)
  have h3 : F.R ^ (2 * l + 3) / (2 * (l : ℝ) + 3) ≤ F.R ^ (2 * l + 3) :=
    div_le_self (by positivity) (by have : (0 : ℝ) ≤ l := l.cast_nonneg; linarith)
  calc 25 / 16 * (F.k ^ (2 * l) / (Nat.doubleFactorial (2 * l + 1) : ℝ) ^ 2) * (F.R ^ (2 * l + 3) / (2 * (l : ℝ) + 3))
      ≤ 25 / 16 * F.k ^ (2 * l) * F.R ^ (2 * l + 3) := by gcongr
    _ = 25 / 16 * F.R ^ 3 * (F.k * F.R) ^ (2 * l) := by rw [mul_pow]; ring
    _ ≤ 25 / 16 * F.R ^ 3 * 1 := by have := F.hR; gcongr
    _ = _ := mul_one _

noncomputable def CW : ℝ := F.k * (25 / 16 * F.R ^ 3)

theorem Om_abs (l : ℕ) : |F.Om l| ≤ F.CW := by
  have h1 := alSq_pos l F.hk F.hR F.hkR
  rw [Om, abs_of_pos (mul_pos F.hk h1), CW]
  exact mul_le_mul_of_nonneg_left (F.alSq_le l) F.hk.le

theorem CW_nonneg : 0 ≤ F.CW := (abs_nonneg _).trans (F.Om_abs 0)

/-- `W = HΩHᵗ`. -/
noncomputable def Wn : XR F.R →L[ℂ] XR F.R :=
  cong (F.h_on n) (mCLM fun p => if p.1 = p.2 then F.Om p.1.1 else 0)

/-- `G = V + iW`. -/
noncomputable def Gn : XR F.R →L[ℂ] XR F.R := Vre F.k F.R + Complex.I • F.Wn n

noncomputable def CG : ℝ := ‖Vre F.k F.R‖ + F.CW

theorem Wn_norm : ‖F.Wn n‖ ≤ F.CW := by
  have h1 := diag_norm (ι := WI n) (om := fun i : WI n => F.Om i.1) F.CW_nonneg fun i => F.Om_abs i.1
  exact (cong_norm (F.h_on n) _).trans h1

theorem Gn_norm : ‖F.Gn n‖ ≤ F.CG := by
  have h1 : ‖F.Gn n‖ ≤ ‖Vre F.k F.R‖ + ‖Complex.I • F.Wn n‖ := norm_add_le _ _
  have h2 : ‖Complex.I • F.Wn n‖ = ‖F.Wn n‖ := by rw [norm_smul Complex.I (F.Wn n), Complex.norm_I, one_mul]
  have h3 := F.Wn_norm n
  unfold CG; linarith

/-- `Λ_M(T) = tr(M HᵗTH) = Σ_{ab} M_{ab}(HᵗTH)_{ba}`. -/
noncomputable def LamM (M : Matrix (WI n) (WI n) ℂ) : (XR F.R →L[ℂ] XR F.R) →L[ℂ] ℂ :=
  ∑ a, ∑ b, M a b • (innerSL ℂ (F.h n b)).comp (ContinuousLinearMap.apply ℂ (XR F.R) (F.h n a))

theorem LamM_apply (M : Matrix (WI n) (WI n) ℂ) (T : XR F.R →L[ℂ] XR F.R) :
    F.LamM n M T = ∑ a, ∑ b, M a b * inner ℂ (F.h n b) (T (F.h n a)) := by
  simp [LamM, ContinuousLinearMap.sum_apply]

theorem LamM_norm {M : Matrix (WI n) (WI n) ℂ} {CM : ℝ} (hC : 0 ≤ CM) (hM : ∀ a b, ‖M a b‖ ≤ CM) :
    ‖F.LamM n M‖ ≤ CM * ((n : ℝ) + 1) ^ 8 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
  rw [LamM_apply]
  have h1 : ∀ a b, ‖M a b * inner ℂ (F.h n b) (T (F.h n a))‖ ≤ CM * ‖T‖ := by
    intro a b
    rw [norm_mul]
    refine mul_le_mul (hM a b) ?_ (norm_nonneg _) hC
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(F.h_on n).1 b, one_mul]
    refine (T.le_opNorm _).trans ?_
    rw [(F.h_on n).1 a, mul_one]
  have hc : (Fintype.card (WI n) : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by exact_mod_cast WI_card n
  calc _ ≤ ∑ _a : WI n, ∑ _b : WI n, CM * ‖T‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => h1 a b))
    _ = (Fintype.card (WI n) : ℝ) * ((Fintype.card (WI n) : ℝ) * (CM * ‖T‖)) := by simp
    _ ≤ ((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 4 * (CM * ‖T‖)) := by gcongr
    _ = _ := by ring

/-- `Sym_d` (Frobenius inner product). -/
def SymF : Submodule ℝ (EuclideanSpace ℝ (WI n × WI n)) where
  carrier := {y | ∀ i j, y (i, j) = y (j, i)}
  zero_mem' := fun i j => rfl
  add_mem' := fun {x y} hx hy i j => by simp [hx i j, hy i j]
  smul_mem' := fun c x hx i j => by simp [hx i j]

theorem cong_add {ι X : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {v : ι → X} (hv : Orthonormal ℂ v) (A B : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    cong hv (A + B) = cong hv A + cong hv B := by
  simp only [cong, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]

/-- `Y ↦ H_bYH_bᵗ`. -/
noncomputable def hYh : SymF n →L[ℝ] (XR F.R →L[ℂ] XR F.R) :=
  LinearMap.mkContinuous
    { toFun := fun y => cong (F.hb_on n) (mCLM fun p => y.1 p)
      map_add' := fun y z => by
        rw [← cong_add]
        congr 1
        ext c i
        simp only [ContinuousLinearMap.add_apply, PiLp.add_apply, mCLM_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (y + z).1 (i, j) = y.1 (i, j) + z.1 (i, j) := rfl
        rw [this]; push_cast; ring
      map_smul' := fun r y => by
        ext1 f
        rw [ContinuousLinearMap.smul_apply, cong_apply, cong_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mCLM_apply, mCLM_apply, ← smul_assoc]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (r • y).1 (i, j) = r * y.1 (i, j) := rfl
        rw [this, Complex.real_smul]; push_cast; ring } 1 (fun y => by
      rw [one_mul]; exact (cong_norm _ _).trans (mCLM_norm y.1))

theorem hYh_norm : ‖F.hYh n‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

end FM

end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.Gn_norm
#print axioms PaperVerify.IM8.FM.LamM_norm
#print axioms PaperVerify.IM8.FM.hYh_norm
