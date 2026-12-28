import PaperVerify.IM8DfWedge

/-!
# lem:diff: complex linear extension of the real Riesz map

`𝔈` is a real Hilbert space with Hilbert basis `b`. `cJ b : 𝔈 → ℓ²(ι;ℂ)` is the coordinate embedding;
`Rz b : (𝔈 →L[ℝ] ℂ) →L[ℂ] ℓ²(ι;ℂ)`, `(Rz b ψ)_i = ψ(b_i)`, is the paper's complex linear extension of the real
Riesz map.
* **`ew`**: the exterior product of `k` vectors of `𝔈`; `ew_inner`, **`ew_norm`**: `‖∧a‖ = √det gram(a)`.
-/

open scoped ComplexInnerProductSpace

namespace PaperVerify.IM8

variable {ι 𝔈 : Type*} [NormedAddCommGroup 𝔈] [InnerProductSpace ℝ 𝔈]

theorem cJ_mem (b : HilbertBasis ι ℝ 𝔈) (x : 𝔈) : Memℓp (fun i => ((inner ℝ (b i) x : ℝ) : ℂ)) 2 := by
  apply mem_l2c
  have h := (lp.memℓp (b.repr x)).summable (by norm_num)
  refine h.congr fun i => ?_
  rw [b.repr_apply_apply]
  simp

noncomputable def cJ (b : HilbertBasis ι ℝ 𝔈) (x : 𝔈) : L2C ι := ⟨_, cJ_mem b x⟩

theorem cJ_apply (b : HilbertBasis ι ℝ 𝔈) (x : 𝔈) (i : ι) : cJ b x i = ((inner ℝ (b i) x : ℝ) : ℂ) := rfl

theorem cJ_inner (b : HilbertBasis ι ℝ 𝔈) (x y : 𝔈) : ⟪cJ b x, cJ b y⟫ = ((inner ℝ x y : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum, ← b.tsum_inner_mul_inner x y, Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [cJ_apply, cJ_apply, RCLike.inner_apply, Complex.conj_ofReal, real_inner_comm x (b i)]
  push_cast; ring

theorem cJ_norm (b : HilbertBasis ι ℝ 𝔈) (x : 𝔈) : ‖cJ b x‖ = ‖x‖ := by
  have h := cJ_inner b x x
  rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h
  have h2 : ‖cJ b x‖ ^ 2 = ‖x‖ ^ 2 := Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- The exterior product of vectors of `𝔈`. -/
noncomputable def ew (b : HilbertBasis ι ℝ 𝔈) {k : ℕ} (a : Fin k → 𝔈) : L2C (Fin k → ι) :=
  wdg fun j => cJ b (a j)

theorem ew_inner (b : HilbertBasis ι ℝ 𝔈) {k : ℕ} (a a' : Fin k → 𝔈) :
    ⟪ew b a, ew b a'⟫ = ((Matrix.det (Matrix.of fun i j => (inner ℝ (a i) (a' j) : ℝ)) : ℝ) : ℂ) := by
  rw [ew, ew, wdg_inner]
  have : (Matrix.of fun i j => ⟪cJ b (a i), cJ b (a' j)⟫) =
      (Matrix.of fun i j => (inner ℝ (a i) (a' j) : ℝ)).map Complex.ofRealHom := by
    ext i j; simp [cJ_inner]
  rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl

theorem ew_norm (b : HilbertBasis ι ℝ 𝔈) {k : ℕ} (a : Fin k → 𝔈) :
    ‖ew b a‖ = Real.sqrt (Matrix.det (Matrix.gram ℝ a)) := by
  have h := ew_inner b a a
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖ew b a‖ ^ 2 = Matrix.det (Matrix.gram ℝ a) := by
    have : ‖ew b a‖ ^ 2 = Matrix.det (Matrix.of fun i j => (inner ℝ (a i) (a j) : ℝ)) :=
      Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h)
    exact this
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

variable [CompleteSpace 𝔈]

/-- The real Riesz vector: `⟪rz φ, e⟫ = φ e`. -/
noncomputable def rz (φ : 𝔈 →L[ℝ] ℝ) : 𝔈 := (InnerProductSpace.toDual ℝ 𝔈).symm φ

theorem rz_inner (φ : 𝔈 →L[ℝ] ℝ) (e : 𝔈) : inner ℝ (rz φ) e = φ e :=
  InnerProductSpace.toDual_symm_apply

theorem rz_norm (φ : 𝔈 →L[ℝ] ℝ) : ‖rz φ‖ = ‖φ‖ := LinearIsometryEquiv.norm_map _ _

noncomputable def Rf (b : HilbertBasis ι ℝ 𝔈) (ψ : 𝔈 →L[ℝ] ℂ) : L2C ι :=
  cJ b (rz (Complex.reCLM.comp ψ)) + Complex.I • cJ b (rz (Complex.imCLM.comp ψ))

theorem Rf_apply (b : HilbertBasis ι ℝ 𝔈) (ψ : 𝔈 →L[ℝ] ℂ) (i : ι) : Rf b ψ i = ψ (b i) := by
  have h : Rf b ψ i = cJ b (rz (Complex.reCLM.comp ψ)) i + Complex.I * cJ b (rz (Complex.imCLM.comp ψ)) i := rfl
  rw [h, cJ_apply, cJ_apply, real_inner_comm, rz_inner, real_inner_comm, rz_inner]
  apply Complex.ext <;> simp

theorem Rf_norm (b : HilbertBasis ι ℝ 𝔈) (ψ : 𝔈 →L[ℝ] ℂ) : ‖Rf b ψ‖ ≤ 2 * ‖ψ‖ := by
  have h1 : ‖Complex.reCLM.comp ψ‖ ≤ ‖ψ‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.reCLM_norm, one_mul]
  have h2 : ‖Complex.imCLM.comp ψ‖ ≤ ‖ψ‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.imCLM_norm, one_mul]
  calc ‖Rf b ψ‖ ≤ ‖cJ b (rz (Complex.reCLM.comp ψ))‖ + ‖Complex.I • cJ b (rz (Complex.imCLM.comp ψ))‖ :=
        norm_add_le _ _
    _ = ‖Complex.reCLM.comp ψ‖ + ‖Complex.imCLM.comp ψ‖ := by
        rw [norm_smul, Complex.norm_I, one_mul, cJ_norm, cJ_norm, rz_norm, rz_norm]
    _ ≤ 2 * ‖ψ‖ := by linarith

noncomputable def Rz (b : HilbertBasis ι ℝ 𝔈) : (𝔈 →L[ℝ] ℂ) →L[ℂ] L2C ι :=
  LinearMap.mkContinuous
    { toFun := Rf b
      map_add' := fun φ ψ => by
        apply lp.ext; funext i
        have h : (Rf b φ + Rf b ψ) i = Rf b φ i + Rf b ψ i := rfl
        rw [h, Rf_apply, Rf_apply, Rf_apply]; rfl
      map_smul' := fun c ψ => by
        apply lp.ext; funext i
        have h : (c • Rf b ψ) i = c * Rf b ψ i := rfl
        rw [RingHom.id_apply, h, Rf_apply, Rf_apply]; rfl } 2 (Rf_norm b)

theorem Rz_apply (b : HilbertBasis ι ℝ 𝔈) (ψ : 𝔈 →L[ℝ] ℂ) (i : ι) : Rz b ψ i = ψ (b i) := Rf_apply b ψ i

theorem Rz_norm (b : HilbertBasis ι ℝ 𝔈) (ψ : 𝔈 →L[ℝ] ℂ) : ‖Rz b ψ‖ ≤ 2 * ‖ψ‖ := Rf_norm b ψ

/-- On the real axis: `½(R ψ + conj R ψ) = J(rz Re ψ)`. -/
theorem Rz_real (b : HilbertBasis ι ℝ 𝔈) (ψ : 𝔈 →L[ℝ] ℂ) :
    (1 / 2 : ℂ) • (Rz b ψ + star (Rz b ψ)) = cJ b (rz (Complex.reCLM.comp ψ)) := by
  apply lp.ext; funext i
  have h : ((1 / 2 : ℂ) • (Rz b ψ + star (Rz b ψ))) i = 1 / 2 * (Rz b ψ i + star (Rz b ψ i)) := rfl
  rw [h, Rz_apply, cJ_apply, real_inner_comm, rz_inner]
  apply Complex.ext
  · simp; ring
  · simp

end PaperVerify.IM8

#print axioms PaperVerify.IM8.ew_norm
#print axioms PaperVerify.IM8.Rz_real
