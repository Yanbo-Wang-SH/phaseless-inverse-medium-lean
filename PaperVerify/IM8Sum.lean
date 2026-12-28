import Mathlib

/-!
# lem:sum: a sum of squares estimate on the torus

Lemma `lem:sum` of the paper: if `E ⊂ ℤ³`, `α > 3/2` and `‖R_ℓ‖_{H^α(𝕋³)} ≤ B` (`ℓ ∈ E`),
then for `p ∈ L²(𝕋³)`, `∑_{ℓ∈E} |(pR_ℓ)^(ℓ)|² ≤ B² (∑_m ⟨m⟩^{-2α}) ‖p‖²_{L²}`.

The torus here is Mathlib's `UnitAddTorus` (period 1, probability measure), with Fourier coefficients
`mFourierCoeff`; it differs from `ℝ³/(2πℤ)³` with the normalized measure `(2π)^{-3}dx` of the paper only by the
change of variables `x ↦ x/2π`, and the coefficients are the same.
`⟨m⟩² = 1 + |m|²` is written `jap2 m`, and `⟨m⟩^{2α} = (jap2 m)^α`.

* `coeff_mul`: `(pR)^(ℓ) = ∑_m p^(ℓ−m) R^(m)`;
* `sum_core`: any dimension, with summability of the weight as a hypothesis;
* `summable_jap2`: in dimension three `∑_m ⟨m⟩^{-2α}` converges for `α > 3/2`;
* `lem_sum`: the statement of the paper.
-/

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate ENNReal

namespace PaperVerify.IM8

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

section General
variable {d : Type*} [Fintype d]

/-- `⟨m⟩² = 1 + |m|²`. -/
def jap2 (m : d → ℤ) : ℝ := 1 + ∑ i, (m i : ℝ) ^ 2

lemma jap2_pos (m : d → ℤ) : 0 < jap2 m := by unfold jap2; positivity

/-- The Fourier coefficients of a product are a convolution. -/
lemma coeff_mul (p R : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (ℓ : d → ℤ) :
    HasSum (fun m => mFourierCoeff (⇑p) (ℓ - m) * mFourierCoeff (⇑R) m)
      (mFourierCoeff (fun t => p t * R t) ℓ) := by
  have hq : MemLp (fun t => conj (p t) * mFourier ℓ t) 2 volume := by
    refine (Lp.memLp p).of_le ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable p)).mul
        (mFourier ℓ).continuous.aestronglyMeasurable
    · rw [norm_mul, RCLike.norm_conj]
      have h1 : ‖mFourier ℓ t‖ ≤ 1 := by
        have := (mFourier ℓ).norm_coe_le_norm t
        rwa [mFourier_norm] at this
      nlinarith [norm_nonneg (p t)]
  have hqae : hq.toLp _ =ᵐ[volume] fun t => conj (p t) * mFourier ℓ t := hq.coeFn_toLp
  have h := hasSum_prod_mFourierCoeff (hq.toLp _) R
  have hI : ∫ t, conj ((hq.toLp _) t) * R t = mFourierCoeff (fun t => p t * R t) ℓ := by
    unfold mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hqae] with t ht
    rw [ht]
    simp only [map_mul, Complex.conj_conj, ← mFourier_neg, smul_eq_mul]
    ring
  have hc : ∀ m, conj (mFourierCoeff (⇑(hq.toLp _)) m) = mFourierCoeff (⇑p) (ℓ - m) := by
    intro m
    unfold mFourierCoeff
    rw [← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hqae] with t ht
    rw [ht, smul_eq_mul, smul_eq_mul, show -(ℓ - m) = m + (-ℓ) by abel, mFourier_add,
      mFourier_neg (n := ℓ), mFourier_neg (n := m)]
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [hI] at h
  simpa only [hc] using h

/-- **General form of lem:sum** (any dimension, with summability of the weight as a hypothesis). -/
theorem sum_core (E : Set (d → ℤ)) (α B : ℝ)
    (hW : Summable fun m : d → ℤ => jap2 m ^ (-α))
    (R : (d → ℤ) → Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (hR : ∀ ℓ ∈ E, Summable (fun m => jap2 m ^ α * ‖mFourierCoeff (⇑(R ℓ)) m‖ ^ 2) ∧
      ∑' m, jap2 m ^ α * ‖mFourierCoeff (⇑(R ℓ)) m‖ ^ 2 ≤ B ^ 2)
    (p : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    Summable (fun ℓ : E => ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ^ 2) ∧
      ∑' ℓ : E, ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ^ 2 ≤
        B ^ 2 * (∑' m : d → ℤ, jap2 m ^ (-α)) * ∫ t, ‖p t‖ ^ 2 := by
  classical
  have hPars := hasSum_sq_mFourierCoeff p
  have hP2 : ∀ n, ‖mFourierCoeff (⇑p) n‖ ^ 2 ≤ ∫ t, ‖p t‖ ^ 2 := fun n =>
    le_hasSum hPars n (fun j _ => sq_nonneg _)
  have hu : ∀ m : d → ℤ, 0 < jap2 m ^ (-α) := fun m => Real.rpow_pos_of_pos (jap2_pos m) _
  -- `X ℓ`
  have hXs : ∀ ℓ : d → ℤ,
      Summable fun m => jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) (ℓ - m)‖ ^ 2 := by
    intro ℓ
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (hu m).le (sq_nonneg _))
      (fun m => mul_le_mul_of_nonneg_left (hP2 _) (hu m).le) (hW.mul_right _)
  -- step A
  have hA : ∀ ℓ ∈ E, ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ^ 2 ≤
      B ^ 2 * ∑' m, jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) (ℓ - m)‖ ^ 2 := by
    intro ℓ hℓ
    obtain ⟨hRs, hRb⟩ := hR ℓ hℓ
    have hX0 : 0 ≤ ∑' m, jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) (ℓ - m)‖ ^ 2 :=
      tsum_nonneg fun m => mul_nonneg (hu m).le (sq_nonneg _)
    have hfin : ∀ s : Finset (d → ℤ),
        ∑ m ∈ s, ‖mFourierCoeff (⇑p) (ℓ - m)‖ * ‖mFourierCoeff (⇑(R ℓ)) m‖ ≤
          Real.sqrt ((∑' m, jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) (ℓ - m)‖ ^ 2) * B ^ 2) := by
      intro s
      have hZ0 : 0 ≤ ∑ m ∈ s, ‖mFourierCoeff (⇑p) (ℓ - m)‖ * ‖mFourierCoeff (⇑(R ℓ)) m‖ :=
        Finset.sum_nonneg fun m _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun m => Real.sqrt (jap2 m ^ (-α)) * ‖mFourierCoeff (⇑p) (ℓ - m)‖)
        (fun m => ‖mFourierCoeff (⇑(R ℓ)) m‖ / Real.sqrt (jap2 m ^ (-α)))
      have e1 : ∀ m, Real.sqrt (jap2 m ^ (-α)) * ‖mFourierCoeff (⇑p) (ℓ - m)‖ *
          (‖mFourierCoeff (⇑(R ℓ)) m‖ / Real.sqrt (jap2 m ^ (-α))) =
          ‖mFourierCoeff (⇑p) (ℓ - m)‖ * ‖mFourierCoeff (⇑(R ℓ)) m‖ := by
        intro m
        have : Real.sqrt (jap2 m ^ (-α)) ≠ 0 := (Real.sqrt_pos.2 (hu m)).ne'
        field_simp
      have e2 : ∀ m, (Real.sqrt (jap2 m ^ (-α)) * ‖mFourierCoeff (⇑p) (ℓ - m)‖) ^ 2 =
          jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) (ℓ - m)‖ ^ 2 := by
        intro m; rw [mul_pow, Real.sq_sqrt (hu m).le]
      have e3 : ∀ m, (‖mFourierCoeff (⇑(R ℓ)) m‖ / Real.sqrt (jap2 m ^ (-α))) ^ 2 =
          jap2 m ^ α * ‖mFourierCoeff (⇑(R ℓ)) m‖ ^ 2 := by
        intro m
        rw [div_pow, Real.sq_sqrt (hu m).le, Real.rpow_neg (jap2_pos m).le, div_inv_eq_mul,
          mul_comm]
      simp only [e1, e2, e3] at hcs
      have h1 : ∑ m ∈ s, jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) (ℓ - m)‖ ^ 2 ≤
          ∑' m, jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) (ℓ - m)‖ ^ 2 :=
        (hXs ℓ).sum_le_tsum s (fun m _ => mul_nonneg (hu m).le (sq_nonneg _))
      have h2 : ∑ m ∈ s, jap2 m ^ α * ‖mFourierCoeff (⇑(R ℓ)) m‖ ^ 2 ≤ B ^ 2 :=
        (hRs.sum_le_tsum s (fun m _ => mul_nonneg
          (Real.rpow_pos_of_pos (jap2_pos m) _).le (sq_nonneg _))).trans hRb
      have h3 : (∑ m ∈ s, ‖mFourierCoeff (⇑p) (ℓ - m)‖ * ‖mFourierCoeff (⇑(R ℓ)) m‖) ^ 2 ≤
          (∑' m, jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) (ℓ - m)‖ ^ 2) * B ^ 2 :=
        hcs.trans (mul_le_mul h1 h2
          (Finset.sum_nonneg fun m _ => mul_nonneg
            (Real.rpow_pos_of_pos (jap2_pos m) _).le (sq_nonneg _)) hX0)
      have h4 := Real.sqrt_le_sqrt h3
      rwa [Real.sqrt_sq hZ0] at h4
    have hsum : Summable fun m =>
        ‖mFourierCoeff (⇑p) (ℓ - m)‖ * ‖mFourierCoeff (⇑(R ℓ)) m‖ :=
      summable_of_sum_le (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hfin
    have hle := hsum.tsum_le_of_sum_le hfin
    have hconv := coeff_mul p (R ℓ) ℓ
    have hn : ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ≤
        Real.sqrt ((∑' m, jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) (ℓ - m)‖ ^ 2) * B ^ 2) := by
      rw [← hconv.tsum_eq]
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · simpa only [norm_mul] using hsum
      · simpa only [norm_mul] using hle
    have h5 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [Real.sq_sqrt (mul_nonneg hX0 (sq_nonneg _))] at h5
    linarith
  -- step B
  have hBstep : ∀ s : Finset E,
      ∑ ℓ ∈ s, ∑' m, jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) ((ℓ : d → ℤ) - m)‖ ^ 2 ≤
        (∑' m : d → ℤ, jap2 m ^ (-α)) * ∫ t, ‖p t‖ ^ 2 := by
    intro s
    have hsw := Summable.tsum_finsetSum (s := s)
      (f := fun (ℓ : E) (m : d → ℤ) =>
        jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) ((ℓ : d → ℤ) - m)‖ ^ 2) (fun ℓ _ => hXs ℓ)
    have hss : Summable fun m : d → ℤ => ∑ ℓ ∈ s,
        jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) ((ℓ : d → ℤ) - m)‖ ^ 2 :=
      summable_sum (s := s) (f := fun (ℓ : E) (m : d → ℤ) =>
        jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) ((ℓ : d → ℤ) - m)‖ ^ 2) (fun ℓ _ => hXs ℓ)
    rw [← hsw, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun m => ?_) hss (hW.mul_right _)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hu m).le
    have hinj : Set.InjOn (fun ℓ : E => (ℓ : d → ℤ) - m) s := by
      intro x _ y _ hxy
      exact Subtype.ext (sub_left_injective hxy)
    have := Finset.sum_image (f := fun n => ‖mFourierCoeff (⇑p) n‖ ^ 2) hinj
    rw [← this]
    exact sum_le_hasSum _ (fun n _ => sq_nonneg _) hPars
  -- step C
  have hC : ∀ s : Finset E, ∑ ℓ ∈ s, ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ^ 2 ≤
      B ^ 2 * (∑' m : d → ℤ, jap2 m ^ (-α)) * ∫ t, ‖p t‖ ^ 2 := by
    intro s
    have h1 : ∑ ℓ ∈ s, ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ^ 2 ≤
        ∑ ℓ ∈ s, B ^ 2 * ∑' m, jap2 m ^ (-α) * ‖mFourierCoeff (⇑p) ((ℓ : d → ℤ) - m)‖ ^ 2 :=
      Finset.sum_le_sum fun ℓ _ => hA ℓ ℓ.2
    rw [← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (hBstep s) (sq_nonneg B)
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := by ring
  have hsumm := summable_of_sum_le (fun ℓ : E => sq_nonneg _) hC
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hC⟩

end General

/-! ### Summability of the weight in dimension three -/

lemma summable_g1 {β : ℝ} (hβ : 1 < 2 * β) :
    Summable fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (-β) := by
  have h1 : Summable fun n : ℤ => |(n : ℝ)| ^ (-(2 * β)) := Real.summable_abs_int_rpow hβ
  have h2 : Summable fun n : ℤ => (if n = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => by
      rw [if_neg (by simpa using hn)])
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _) (fun n => ?_)
    (h1.add h2)
  by_cases hn : n = 0
  · subst hn
    have h0 : (0 : ℝ) ≤ |((0 : ℤ) : ℝ)| ^ (-(2 * β)) := Real.rpow_nonneg (abs_nonneg _) _
    have h1' : (1 + ((0 : ℤ) : ℝ) ^ 2) ^ (-β) = 1 := by simp
    rw [h1', if_pos rfl]; linarith
  · rw [if_neg hn, add_zero]
    have hpos : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
    have e : |(n : ℝ)| ^ (-(2 * β)) = ((n : ℝ) ^ 2) ^ (-β) := by
      rw [← sq_abs, ← Real.rpow_natCast |(n : ℝ)| 2, ← Real.rpow_mul hpos.le]
      congr 1; push_cast; ring
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

lemma summable_jap2 {α : ℝ} (hα : 3 / 2 < α) :
    Summable fun m : Fin 3 → ℤ => jap2 m ^ (-α) := by
  have hg := summable_g1 (β := α / 3) (by linarith)
  have hg0 : ∀ n : ℤ, 0 ≤ (1 + (n : ℝ) ^ 2) ^ (-(α / 3)) := fun n =>
    Real.rpow_nonneg (by positivity) _
  have hF := hg.mul_of_nonneg (hg.mul_of_nonneg hg hg0 hg0) hg0
    (fun x => mul_nonneg (hg0 _) (hg0 _))
  let e : (Fin 3 → ℤ) ≃ ℤ × ℤ × ℤ :=
    { toFun := fun m => (m 0, m 1, m 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun m => by ext i; fin_cases i <;> rfl
      right_inv := fun t => rfl }
  have hF' := (e.summable_iff).2 hF
  refine Summable.of_nonneg_of_le (fun m => Real.rpow_nonneg (jap2_pos m).le _) (fun m => ?_) hF'
  show jap2 m ^ (-α) ≤ (1 + (m 0 : ℝ) ^ 2) ^ (-(α / 3)) *
    ((1 + (m 1 : ℝ) ^ 2) ^ (-(α / 3)) * (1 + (m 2 : ℝ) ^ 2) ^ (-(α / 3)))
  have hJ : jap2 m = 1 + ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2) := by
    unfold jap2; rw [Fin.sum_univ_three]
  have hJpos := jap2_pos m
  have hsplit : jap2 m ^ (-α) =
      jap2 m ^ (-(α / 3)) * (jap2 m ^ (-(α / 3)) * jap2 m ^ (-(α / 3))) := by
    rw [← Real.rpow_add hJpos, ← Real.rpow_add hJpos]; congr 1; ring
  have hexp : -(α / 3) ≤ 0 := by linarith
  have l0 : 1 + (m 0 : ℝ) ^ 2 ≤ jap2 m := by
    rw [hJ]; nlinarith [sq_nonneg (m 1 : ℝ), sq_nonneg (m 2 : ℝ)]
  have l1 : 1 + (m 1 : ℝ) ^ 2 ≤ jap2 m := by
    rw [hJ]; nlinarith [sq_nonneg (m 0 : ℝ), sq_nonneg (m 2 : ℝ)]
  have l2 : 1 + (m 2 : ℝ) ^ 2 ≤ jap2 m := by
    rw [hJ]; nlinarith [sq_nonneg (m 0 : ℝ), sq_nonneg (m 1 : ℝ)]
  have b0 : jap2 m ^ (-(α / 3)) ≤ (1 + (m 0 : ℝ) ^ 2) ^ (-(α / 3)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) l0 hexp
  have b1 : jap2 m ^ (-(α / 3)) ≤ (1 + (m 1 : ℝ) ^ 2) ^ (-(α / 3)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) l1 hexp
  have b2 : jap2 m ^ (-(α / 3)) ≤ (1 + (m 2 : ℝ) ^ 2) ^ (-(α / 3)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) l2 hexp
  have p0 : 0 ≤ jap2 m ^ (-(α / 3)) := Real.rpow_nonneg hJpos.le _
  rw [hsplit]
  exact mul_le_mul b0 (mul_le_mul b1 b2 p0 (hg0 _)) (mul_nonneg p0 p0) (hg0 _)

/-- **Lemma lem:sum**. The squared `H^α(𝕋³)` norm is written as `∑_m ⟨m⟩^{2α}|R^(m)|²`. -/
theorem lem_sum (E : Set (Fin 3 → ℤ)) {α : ℝ} (hα : 3 / 2 < α) (B : ℝ)
    (R : (Fin 3 → ℤ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3))))
    (hR : ∀ ℓ ∈ E, Summable (fun m => jap2 m ^ α * ‖mFourierCoeff (⇑(R ℓ)) m‖ ^ 2) ∧
      ∑' m, jap2 m ^ α * ‖mFourierCoeff (⇑(R ℓ)) m‖ ^ 2 ≤ B ^ 2)
    (p : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3)))) :
    Summable (fun m : Fin 3 → ℤ => jap2 m ^ (-α)) ∧
    Summable (fun ℓ : E => ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ^ 2) ∧
      ∑' ℓ : E, ‖mFourierCoeff (fun t => p t * R ℓ t) ℓ‖ ^ 2 ≤
        B ^ 2 * (∑' m : Fin 3 → ℤ, jap2 m ^ (-α)) * ∫ t, ‖p t‖ ^ 2 :=
  ⟨summable_jap2 hα, sum_core E α B (summable_jap2 hα) R hR p⟩

end

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sum_core
#print axioms PaperVerify.IM8.lem_sum
