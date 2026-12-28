import PaperVerify.IM8Sample
import PaperVerify.IM8CubeBasis2
import PaperVerify.IM8CgoCoeff

/-!
# Fourier expansion of functions compactly supported in the box `(−a,a)³`

`κ = 1/(2a)`, `pwE ν x = e^{2πi⟨ν,x⟩}`.
* `box_repr`: the coefficients in `cubeBasis` are `κ³ θ_m 𝓕p(κm)`, `|θ_m| = 1`;
* **`box_parseval`**: `κ³ Σ_m |𝓕p(κm)|² = ∫|p|²`;
* **`box_series`**: if the coefficients are absolutely summable, then `p(x) = Σ_m κ³𝓕p(κm+σ) e^{2πi⟨κm+σ,x⟩}`
  in the box, for any shift `σ` (`σ = (1/4a)e₁` is the antiperiodic basis of the paper).
-/

open MeasureTheory Set FourierTransform Filter UnitAddTorus
open scoped Real ENNReal RealInnerProductSpace Topology ComplexConjugate

namespace PaperVerify.IM8

/-- `e^{2πi⟨ν,x⟩}`. -/
noncomputable def pwE (ν x : E3) : ℂ := Complex.exp (((2 * π * ⟪ν, x⟫ : ℝ) : ℂ) * Complex.I)

theorem pwE_norm (ν x : E3) : ‖pwE ν x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem pwE_add (μ ν x : E3) : pwE (μ + ν) x = pwE μ x * pwE ν x := by
  unfold pwE; rw [← Complex.exp_add, inner_add_left]; congr 1; push_cast; ring
theorem pwE_cont (ν : E3) : Continuous (pwE ν) := by unfold pwE; fun_prop

variable {a : ℝ}

/-- The open box. -/
def bx (a : ℝ) : Set E3 := {x | ∀ i, |x i| < a}

theorem bx_open (a : ℝ) : IsOpen (bx a) := by
  have : bx a = ⋂ i : Fin 3, {x : E3 | |x i| < a} := by ext x; simp [bx]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- Normalized volume. -/
theorem muA_int [Fact (0 < a)] {f : E3 → ℂ} (hf : ∀ x, x ∉ bx a → f x = 0) :
    ∫ y, f (WithLp.toLp 2 y) ∂(muA (Fin 3) a) = (((1 / (2 * a)) ^ 3 : ℝ) : ℂ) * ∫ x, f x := by
  have ha : 0 < a := Fact.out
  rw [muA_eq, integral_smul_measure, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding f]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), Fintype.card_fin, Complex.real_smul]
  · intro y hy
    refine hf _ fun h => hy ?_
    rw [mem_univ_pi]; intro i
    have := abs_lt.mp (h i); exact ⟨this.1, this.2.le⟩

/-- The phase constants `θ_m`. -/
noncomputable def thB (m : Fin 3 → ℤ) : ℂ := Complex.exp (((π * ∑ i, (m i : ℝ) : ℝ) : ℂ) * Complex.I)
theorem thB_norm (m : Fin 3 → ℤ) : ‖thB m‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem mF_phi (ha : 0 < a) (m : Fin 3 → ℤ) (y : Fin 3 → ℝ) :
    mFourier m (phiA (Fin 3) a y) = thB m * pwE ((1 / (2 * a)) • zv m) (WithLp.toLp 2 y) := by
  simp only [mFourier, ContinuousMap.coe_mk, phiA, phi1, AddCircle.fourier_coe_apply, thB, pwE]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [zv, dotProduct, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, Pi.star_apply, star_trivial]
  push_cast
  field_simp
  ring

variable {p : E3 → ℂ}

theorem four_pw (ν : E3) : 𝓕 p ν = ∫ x, conj (pwE ν x) * p x := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show Complex.exp (↑(-2 * π * ⟪x, ν⟫) * Complex.I) • p x = conj (pwE ν x) * p x
  unfold pwE
  rw [← Complex.exp_conj, smul_eq_mul, real_inner_comm]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

/-- Pullback to `ℝ³ = Fin 3 → ℝ`. -/
theorem pull_mem [Fact (0 < a)] (hc : Continuous p) (hb : ∃ B, ∀ x, ‖p x‖ ≤ B) :
    MemLp (fun y : Fin 3 → ℝ => p (WithLp.toLp 2 y)) 2 (muA (Fin 3) a) := by
  obtain ⟨B, hB⟩ := hb
  exact MemLp.of_bound (hc.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable B
    (Eventually.of_forall fun y => hB _)

theorem box_repr [Fact (0 < a)] (hc : Continuous p) (hb : ∃ B, ∀ x, ‖p x‖ ≤ B)
    (hs : ∀ x, x ∉ bx a → p x = 0) (m : Fin 3 → ℤ) :
    (cubeBasis (Fin 3) (a := a)).repr ((pull_mem hc hb).toLp _) m =
      (((1 / (2 * a)) ^ 3 : ℝ) : ℂ) * (conj (thB m) * 𝓕 p ((1 / (2 * a)) • zv m)) := by
  have ha : 0 < a := Fact.out
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  have h1 : ∫ y, inner ℂ ((cubeBasis (Fin 3) (a := a) m : (Fin 3 → ℝ) → ℂ) y)
      (((pull_mem (a := a) hc hb).toLp _ : (Fin 3 → ℝ) → ℂ) y) ∂(muA (Fin 3) a) =
      ∫ y, (fun x => conj (thB m) * (conj (pwE ((1 / (2 * a)) • zv m) x) * p x)) (WithLp.toLp 2 y)
        ∂(muA (Fin 3) a) := by
    refine integral_congr_ae ?_
    filter_upwards [cubeBasis_ae (Fin 3) (a := a) m, (pull_mem (a := a) hc hb).coeFn_toLp] with y e1 e2
    rw [e1, e2, mF_phi ha, RCLike.inner_apply, map_mul]; ring
  rw [h1]
  refine (muA_int (a := a) (f := fun x => conj (thB m) * (conj (pwE ((1 / (2 * a)) • zv m) x) * p x))
    fun x hx => by rw [hs x hx, mul_zero, mul_zero]).trans ?_
  rw [integral_const_mul, ← four_pw]

/-- **Parseval**. -/
theorem box_parseval [Fact (0 < a)] (hc : Continuous p) (hb : ∃ B, ∀ x, ‖p x‖ ≤ B)
    (hs : ∀ x, x ∉ bx a → p x = 0) :
    ENNReal.ofReal ((1 / (2 * a)) ^ 3) * ∑' m : Fin 3 → ℤ, ‖𝓕 p ((1 / (2 * a)) • zv m)‖ₑ ^ (2 : ℝ) =
      ∫⁻ x, ‖p x‖ₑ ^ (2 : ℝ) := by
  have ha : 0 < a := Fact.out
  set P := (pull_mem (a := a) hc hb).toLp _
  set A : ℝ := (1 / (2 * a)) ^ 3
  have hA : 0 < A := by positivity
  have h1 := sumsq_lp ((cubeBasis (Fin 3) (a := a)).repr P)
  rw [LinearIsometryEquiv.norm_map] at h1
  have h2 : ∀ m, ‖(cubeBasis (Fin 3) (a := a)).repr P m‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal A ^ (2 : ℝ) * ‖𝓕 p ((1 / (2 * a)) • zv m)‖ₑ ^ (2 : ℝ) := by
    intro m
    rw [box_repr hc hb hs m]
    have : ‖((A : ℝ) : ℂ) * (conj (thB m) * 𝓕 p ((1 / (2 * a)) • zv m))‖ₑ =
        ENNReal.ofReal A * ‖𝓕 p ((1 / (2 * a)) • zv m)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_mul, RCLike.norm_conj, thB_norm, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, ENNReal.ofReal_mul hA.le]
    rw [this, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  simp_rw [h2] at h1
  rw [ENNReal.tsum_mul_left] at h1
  -- the right-hand side
  have h3 : ENNReal.ofReal (‖P‖ ^ (2 : ℝ)) = ENNReal.ofReal A * ∫⁻ x, ‖p x‖ₑ ^ (2 : ℝ) := by
    have e1 : ENNReal.ofReal ‖P‖ ^ (2 : ℝ) = ∫⁻ y, ‖p (WithLp.toLp 2 y)‖ₑ ^ (2 : ℝ) ∂(muA (Fin 3) a) := by
      rw [Lp.norm_toLp, ENNReal.ofReal_toReal (pull_mem (a := a) hc hb).eLpNorm_ne_top,
        eLpNorm_two _ _ (pull_mem (a := a) hc hb).aestronglyMeasurable, ← ENNReal.rpow_mul]
      norm_num
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), e1, muA_eq,
      lintegral_smul_measure, setLIntegral_eq_of_support_subset]
    · have h4 := (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp_emb
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding fun x => ‖p x‖ₑ ^ (2 : ℝ)
      rw [h4, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity), smul_eq_mul]
    · intro y hy
      by_contra hc'
      refine hy ?_
      have : (WithLp.toLp 2 y : E3) ∉ bx a := fun h => hc' (by
        rw [mem_univ_pi]; intro i; have := abs_lt.mp (h i); exact ⟨this.1, this.2.le⟩)
      show ‖p (WithLp.toLp 2 y)‖ₑ ^ (2 : ℝ) = 0
      rw [hs _ this]; simp
  rw [h3] at h1
  have hA0 : ENNReal.ofReal A ≠ 0 := by simpa using hA
  have hAt : ENNReal.ofReal A ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.rpow_two, sq, mul_assoc] at h1
  exact (ENNReal.mul_right_inj hA0 hAt).mp h1

/-- A uniformly absolutely convergent series converges in `L²`. -/
theorem lp_hasSum {α ι : Type*} [MeasurableSpace α] [Countable ι] {μ : Measure α} [IsProbabilityMeasure μ]
    {t : ι → Lp ℂ 2 μ} {S : ι → α → ℂ} (ht : ∀ i, (t i : α → ℂ) =ᵐ[μ] S i) {b : ι → ℝ}
    (hb : ∀ i x, ‖S i x‖ ≤ b i) (hbs : Summable b) {G : Lp ℂ 2 μ}
    (hG : (G : α → ℂ) =ᵐ[μ] fun x => ∑' i, S i x) : HasSum t G := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_tsum_compl_atTop_zero b).eventually (gt_mem_nhds (half_pos hε))] with F hF
  rw [dist_eq_norm]
  have hae : ∀ᵐ y ∂μ, ‖((∑ i ∈ F, t i - G : Lp ℂ 2 μ) : α → ℂ) y‖ ≤ ε / 2 := by
    have h1 : ∀ᵐ y ∂μ, ∀ i, (t i : α → ℂ) y = S i y := ae_all_iff.mpr ht
    filter_upwards [h1, Lp.coeFn_sub (∑ i ∈ F, t i) G, hG, Lp.coeFn_finsetSum F t] with y e1 e3 e4 e5
    rw [e3, Pi.sub_apply, e4, e5, Finset.sum_apply, Finset.sum_congr rfl fun i _ => e1 i]
    have hsy : Summable fun i => S i y := Summable.of_norm_bounded hbs fun i => hb i y
    have e7 : ∑ i ∈ F, S i y - ∑' i, S i y = -∑' i : {i // i ∉ F}, S i y := by
      rw [← hsy.sum_add_tsum_subtype_compl F]; ring
    rw [e7, norm_neg]
    have hbs' : Summable fun i : {i // i ∉ F} => b i := hbs.subtype _
    exact (tsum_of_norm_bounded hbs'.hasSum fun i => hb i y).trans hF.le
  refine (Lp.norm_le_of_ae_bound (by positivity) hae).trans_lt ?_
  have : measureUnivNNReal μ = 1 := by unfold measureUnivNNReal; rw [measure_univ]; rfl
  rw [this]; simp; linarith

/-- The expansion with shift `σ = 0`. -/
theorem box_series0 [Fact (0 < a)] (hc : Continuous p) (hb : ∃ B, ∀ x, ‖p x‖ ≤ B)
    (hs : ∀ x, x ∉ bx a → p x = 0) (hsum : Summable fun m : Fin 3 → ℤ => ‖𝓕 p ((1 / (2 * a)) • zv m)‖)
    {x : E3} (hx : x ∈ bx a) :
    p x = ∑' m : Fin 3 → ℤ, (((1 / (2 * a)) ^ 3 : ℝ) : ℂ) * 𝓕 p ((1 / (2 * a)) • zv m) *
      pwE ((1 / (2 * a)) • zv m) x := by
  have ha : 0 < a := Fact.out
  set A : ℝ := (1 / (2 * a)) ^ 3
  have hA : 0 < A := by positivity
  set ν : (Fin 3 → ℤ) → E3 := fun m => (1 / (2 * a)) • zv m
  set c : (Fin 3 → ℤ) → ℂ := fun m => (A : ℂ) * 𝓕 p (ν m)
  have hcs : Summable fun m => ‖c m‖ := by
    simp only [c, norm_mul]; exact hsum.mul_left _
  set g : E3 → ℂ := fun x => ∑' m, c m * pwE (ν m) x
  have hgb : ∀ m x, ‖c m * pwE (ν m) x‖ ≤ ‖c m‖ := fun m x => by rw [norm_mul, pwE_norm, mul_one]
  have hgc : Continuous g := continuous_tsum (fun m => continuous_const.mul (pwE_cont _)) hcs hgb
  have hgB : ∃ B, ∀ x, ‖g x‖ ≤ B := ⟨∑' m, ‖c m‖, fun x => tsum_of_norm_bounded hcs.hasSum fun m => hgb m x⟩
  set P := (pull_mem (a := a) hc hb).toLp _
  set G := (pull_mem (a := a) hgc hgB).toLp _
  set b := cubeBasis (Fin 3) (a := a)
  -- `G = Σ (repr P m) b_m`
  have hG : HasSum (fun m => b.repr P m • b m) G := by
    have hterm : ∀ m, (b.repr P m • b m : (Fin 3 → ℝ) → ℂ) =ᵐ[muA (Fin 3) a]
        fun y => c m * pwE (ν m) (WithLp.toLp 2 y) := by
      intro m
      filter_upwards [cubeBasis_ae (Fin 3) (a := a) m] with y e1
      rw [Pi.smul_apply, e1, mF_phi ha, smul_eq_mul, box_repr hc hb hs m]
      have e2 : conj (thB m) * thB m = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, thB_norm]; simp
      simp only [c, ν]
      linear_combination ((A : ℂ) * 𝓕 p ((1 / (2 * a)) • zv m) *
        pwE ((1 / (2 * a)) • zv m) (WithLp.toLp 2 y)) * e2
    have hterm' : ∀ m, ((b.repr P m • b m : Lp ℂ 2 (muA (Fin 3) a)) : (Fin 3 → ℝ) → ℂ) =ᵐ[muA (Fin 3) a]
        fun y => c m * pwE (ν m) (WithLp.toLp 2 y) := fun m => (Lp.coeFn_smul _ _).trans (hterm m)
    exact lp_hasSum hterm' (fun m y => hgb m _) hcs (pull_mem (a := a) hgc hgB).coeFn_toLp
  have hPG : P = G := (b.hasSum_repr P).unique hG
  -- equality a.e. ⇒ equality everywhere in the box
  have hae : ∀ᵐ y ∂(muA (Fin 3) a), p (WithLp.toLp 2 y) = g (WithLp.toLp 2 y) := by
    filter_upwards [(pull_mem (a := a) hc hb).coeFn_toLp, (pull_mem (a := a) hgc hgB).coeFn_toLp] with y e1 e2
    rw [← e1, ← e2]; exact congrArg (fun F : Lp ℂ 2 (muA (Fin 3) a) => (F : (Fin 3 → ℝ) → ℂ) y) hPG
  have hbo : IsOpen {y : Fin 3 → ℝ | ∀ i, |y i| < a} := by
    have : {y : Fin 3 → ℝ | ∀ i, |y i| < a} = ⋂ i : Fin 3, {y | |y i| < a} := by ext y; simp
    rw [this]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hae2 : ∀ᵐ y ∂((volume : Measure (Fin 3 → ℝ)).restrict {y | ∀ i, |y i| < a}),
      p (WithLp.toLp 2 y) = g (WithLp.toLp 2 y) := by
    have hc0 : ENNReal.ofReal (1 / (2 * a)) ^ Fintype.card (Fin 3) ≠ 0 := by
      rw [Fintype.card_fin]; exact pow_ne_zero _ (by simpa using ha)
    rw [muA_eq] at hae
    replace hae := (Measure.absolutelyContinuous_smul hc0).ae_le hae
    refine ae_restrict_of_ae_restrict_of_subset (fun y hy => ?_) hae
    rw [mem_univ_pi]; intro i; have := abs_lt.mp (hy i); exact ⟨this.1, this.2.le⟩
  have h9 := Measure.eqOn_open_of_ae_eq hae2 hbo
    (hc.comp (PiLp.continuous_toLp 2 _)).continuousOn (hgc.comp (PiLp.continuous_toLp 2 _)).continuousOn
  exact h9 (show (WithLp.ofLp x) ∈ {y : Fin 3 → ℝ | ∀ i, |y i| < a} from hx)

/-- **The expansion with a shift**. -/
theorem box_series [Fact (0 < a)] (hc : Continuous p) (hb : ∃ B, ∀ x, ‖p x‖ ≤ B)
    (hs : ∀ x, x ∉ bx a → p x = 0) (σ : E3)
    (hsum : Summable fun m : Fin 3 → ℤ => ‖𝓕 p ((1 / (2 * a)) • zv m + σ)‖) {x : E3} (hx : x ∈ bx a) :
    p x = ∑' m : Fin 3 → ℤ, (((1 / (2 * a)) ^ 3 : ℝ) : ℂ) * 𝓕 p ((1 / (2 * a)) • zv m + σ) *
      pwE ((1 / (2 * a)) • zv m + σ) x := by
  set p' : E3 → ℂ := fun x => conj (pwE σ x) * p x
  have hF : ∀ ν, 𝓕 p' ν = 𝓕 p (ν + σ) := fun ν => by
    rw [four_pw, four_pw]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show conj (pwE ν x) * (conj (pwE σ x) * p x) = conj (pwE (ν + σ) x) * p x
    rw [pwE_add, map_mul]; ring
  obtain ⟨B, hB⟩ := hb
  have h := box_series0 (a := a) (p := p') ((Complex.continuous_conj.comp (pwE_cont σ)).mul hc)
    ⟨B, fun x => by simp only [p']; rw [norm_mul, RCLike.norm_conj, pwE_norm, one_mul]; exact hB x⟩
    (fun x hx => by simp only [p']; rw [hs x hx, mul_zero]) (by simpa only [hF] using hsum) hx
  have h1 : pwE σ x * conj (pwE σ x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pwE_norm]; simp
  have h2 : p x = pwE σ x * p' x := by simp only [p']; rw [← mul_assoc, h1, one_mul]
  rw [h2, h, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [hF, pwE_add]; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.box_parseval
#print axioms PaperVerify.IM8.box_series
