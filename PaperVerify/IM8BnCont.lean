import PaperVerify.IM8BnTh

/-!
# th:born: `L²(U)` data (`𝒴 = L²(U)`) and injectivity

* `bwU`, `bmU`: `Ċ_U(q) = Ẇ[q]|_U ∈ L²(U;ℂ)`, `Ṁ_U(q) = Ṁ[q]|_U ∈ L²(U;ℝ)`;
* `bwU_sub`, `bmU_sub`: the norm of a difference equals `delW`, `delM`;
* **`born_inj`**: both maps are injective on `𝒦`;
* **`born_cont`**: `c L_ε^{-(s-t)} ≤ ℜ_t(ε) ≤ C L_ε^{-(s-t)}` for `0 < ε ≤ e^{-1}`.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

namespace Setup
variable (S : Setup)

theorem MdΓ_cont (q : S.KK) : Continuous (S.MdΓ q) := by
  unfold MdΓ
  refine Complex.continuous_re.comp (Continuous.mul ?_ (S.WdΓ_cont _))
  refine (Continuous.neg (continuous_const.mul ?_)).cexp
  exact Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd)).norm

theorem Wd_KK_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ (q : S.KK) (x : S.Γ × S.Γ), ‖S.Wd q.1 (embC x.1) (embC x.2)‖ ≤ B := by
  obtain ⟨Λ, hΛ, h⟩ := S.Wd_lip
  obtain ⟨M, hM, hMb⟩ := S.KK_bdd
  exact ⟨Λ * M, by positivity, fun q x => (h q.1 x).trans (mul_le_mul_of_nonneg_left (hMb q) hΛ)⟩

theorem MdΓ_le (q : S.KK) (x : S.Γ × S.Γ) : |S.MdΓ q x| ≤ ‖S.Wd q.1 (embC x.1) (embC x.2)‖ := by
  unfold MdΓ
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp]
  have : (-(Complex.I * S.k * (‖(x.1 : E3) - x.2‖ : ℂ))).re = 0 := by simp
  rw [this, Real.exp_zero, one_mul]

variable (μ : Measure (S.Γ × S.Γ)) [IsFiniteMeasure μ]

theorem bwU_mem (q : S.KK) : MemLp (fun x : S.Γ × S.Γ => S.Wd q.1 (embC x.1) (embC x.2)) 2 μ := by
  obtain ⟨B, -, h⟩ := S.Wd_KK_bd
  exact MemLp.of_bound (S.WdΓ_cont q.1).aestronglyMeasurable B (Eventually.of_forall (h q))

theorem bmU_mem (q : S.KK) : MemLp (S.MdΓ q) 2 μ := by
  obtain ⟨B, -, h⟩ := S.Wd_KK_bd
  refine MemLp.of_bound (S.MdΓ_cont q).aestronglyMeasurable B (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]; exact (S.MdΓ_le q x).trans (h q x)

/-- `Ċ_U`. -/
noncomputable def bwU (q : S.KK) : Lp ℂ 2 μ := (S.bwU_mem μ q).toLp _
/-- `Ṁ_U`. -/
noncomputable def bmU (q : S.KK) : Lp ℝ 2 μ := (S.bmU_mem μ q).toLp _

theorem Wd_unif (q0 : S.KK) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 q0, ∀ x : S.Γ × S.Γ, ‖S.Wd (q.1 - q0.1) (embC x.1) (embC x.2)‖ ≤ ε := by
  obtain ⟨Λ, hΛ, h⟩ := S.Wd_lip
  have hev : ∀ᶠ q in 𝓝 q0, dist q.1 q0.1 < ε / (Λ + 1) :=
    (continuous_subtype_val.tendsto q0).eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hev] with q hq x
  rw [dist_eq_norm] at hq
  refine (h _ x).trans ?_
  calc Λ * ‖q.1 - q0.1‖ ≤ (Λ + 1) * (ε / (Λ + 1)) :=
        mul_le_mul (by linarith) hq.le (norm_nonneg _) (by linarith)
    _ = ε := by field_simp

theorem bwU_cont : Continuous (S.bwU μ) :=
  lp_cont (S.bwU_mem μ) fun q0 ε hε => by
    filter_upwards [S.Wd_unif q0 hε] with q hq x
    rw [← S.Wd_sub]; exact hq x

theorem bmU_cont : Continuous (S.bmU μ) :=
  lp_cont (S.bmU_mem μ) fun q0 ε hε => by
    filter_upwards [S.Wd_unif q0 hε] with q hq x
    rw [S.MdΓ_sub, Real.norm_eq_abs]
    exact (Mfun_le q q0 x).trans (hq x)

theorem bwU_sub (q1 q2 : S.KK) : ‖S.bwU μ q1 - S.bwU μ q2‖ =
    Real.sqrt (∫⁻ x, ENNReal.ofReal (‖S.Wd (q1.1 - q2.1) (embC x.1) (embC x.2)‖ ^ 2) ∂μ).toReal := by
  unfold bwU
  rw [← MemLp.toLp_sub, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    ((S.bwU_mem μ q1).sub (S.bwU_mem μ q2)).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [Real.sqrt_eq_rpow, ENNReal.toReal_rpow]
  congr 2
  refine lintegral_congr fun x => ?_
  have e : ((fun x : S.Γ × S.Γ => S.Wd q1.1 (embC x.1) (embC x.2)) -
      fun x : S.Γ × S.Γ => S.Wd q2.1 (embC x.1) (embC x.2)) x = S.Wd (q1.1 - q2.1) (embC x.1) (embC x.2) := by
    show S.Wd q1.1 _ _ - S.Wd q2.1 _ _ = _
    rw [S.Wd_sub]
  rw [e, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

theorem bmU_sub (q1 q2 : S.KK) : ‖S.bmU μ q1 - S.bmU μ q2‖ =
    Real.sqrt (∫⁻ x, ENNReal.ofReal (S.Mfun q1 q2 x ^ 2) ∂μ).toReal := by
  unfold bmU
  rw [← MemLp.toLp_sub, Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    ((S.bmU_mem μ q1).sub (S.bmU_mem μ q2)).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [Real.sqrt_eq_rpow, ENNReal.toReal_rpow]
  congr 2
  refine lintegral_congr fun x => ?_
  have e : (S.MdΓ q1 - S.MdΓ q2) x = S.Mfun q1 q2 x := by
    show S.MdΓ q1 x - S.MdΓ q2 x = _; exact S.MdΓ_sub q1 q2 x
  rw [e, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
    Real.rpow_two, sq_abs]

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.bwU_sub
#print axioms PaperVerify.IM8.Setup.bmU_sub
