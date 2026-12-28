import PaperVerify.IM8Field
import PaperVerify.IM8SmpInterp

/-!
# Linearized data and lem:born-rank

* `Setup.bW`, `Setup.bM`: `Ẇ[q](x,y) = ∫_{K_*} Φ(x,z)q(z)Φ(z,y) dz`, `Ṁ[q] = Re(e^{-ik|x-y|}Ẇ[q])`;
* `pieces`: a compact set is split into finitely many small measurable pieces, each inside a small ball;
* `Setup.bn_holo`: `Φ(x,·)` is holomorphic and bounded on a complex neighbourhood of `K_*`, uniformly in `x ∈ Γ`;
* **`Setup.born_rank`** (lem:born-rank): finite-rank approximation `Ẇ_p[q] = Σ_n (Π_p q)_n w_{p,n}`,
  `#n ≤ C₀p³`, with error `≤ C 2^{-p} ∫_{K_*}|q|`. The paper uses Taylor truncation; here the tensor
  interpolation `IM8SmpInterp.interpN` (nodes at roots of unity) is used, and the error bound is in the `L¹` norm
  (stronger than the `L²` norm of the paper, since `‖q‖_{L¹(K_*)} ≤ |K_*|^{1/2}‖q‖_{L²}`).
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace PaperVerify.IM8

/-- A compact set is split into finitely many small measurable pieces, each inside a ball of radius `r`
centred at a point of `K`. -/
theorem pieces {K : Set R3} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (c : Fin n → R3) (A : Fin n → Set R3), (∀ i, c i ∈ K) ∧ (∀ i, MeasurableSet (A i)) ∧
      (∀ i, A i ⊆ ball (c i) r) ∧ ∀ z ∈ K, ∑ i, (A i).indicator (fun _ => (1 : ℝ)) z = 1 := by
  classical
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK hr
  obtain ⟨n, c, -, hc⟩ := htf.fin_param
  let A : Fin n → Set R3 := fun i => ball (c i) r ∩ ⋂ j ∈ Finset.univ.filter (· < i), (ball (c j) r)ᶜ
  refine ⟨n, c, A, fun i => htK (hc ▸ mem_range_self i), fun i => ?_, fun i => inter_subset_left, fun z hz => ?_⟩
  · exact measurableSet_ball.inter (Finset.measurableSet_biInter _ fun j _ => measurableSet_ball.compl)
  · have hz' : ∃ i, z ∈ ball (c i) r := by
      have := hcov hz
      rw [mem_iUnion₂] at this
      obtain ⟨x, hx, hzx⟩ := this
      rw [← hc] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ⟨i, hzx⟩
    set T := Finset.univ.filter (fun i => z ∈ ball (c i) r) with hTd
    have hT : T.Nonempty := let ⟨i, hi⟩ := hz'; ⟨i, by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi⟩
    have hmin := T.min'_mem hT
    have hi0 : z ∈ A (T.min' hT) := by
      refine ⟨(Finset.mem_filter.mp hmin).2, ?_⟩
      simp only [mem_iInter₂, mem_compl_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj hzj
      exact absurd (T.min'_le j (by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact hzj)) (not_le.mpr hj)
    rw [Finset.sum_eq_single (T.min' hT)]
    · rw [indicator_of_mem hi0]
    · intro j _ hj
      apply indicator_of_notMem
      intro hjA
      rcases lt_or_gt_of_ne hj with h | h
      · exact absurd (T.min'_le j (by simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact hjA.1)) (not_le.mpr h)
      · have h2 := hjA.2
        simp only [mem_iInter₂, mem_compl_iff, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        exact h2 _ h hi0.1
    · intro h; exact absurd (Finset.mem_univ _) h

theorem embC_sub_norm (z c : R3) : ‖embC z - embC c‖ ≤ ‖z - c‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have e : (embC z - embC c) i = ((EuclideanSpace.proj i z - EuclideanSpace.proj i c : ℝ) : ℂ) := by
    simp [embC]
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact coord_le z c i

theorem ell_cont (ρ : ℝ) (N : ℕ) (k : Fin N) : Continuous (ell ρ N k) := by
  unfold ell; fun_prop

theorem ell_le {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (k : Fin N) {x : ℂ} (hx : ‖x‖ ≤ ρ / 4) : ‖ell ρ N k x‖ ≤ 2 :=
  (Finset.single_le_sum (f := fun k => ‖ell ρ N k x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans
    (ell_sum hρ hx)

namespace Setup
variable (S : Setup)

/-- Lebesgue measure on `K_*`. -/
noncomputable def μK : Measure R3 := volume.restrict S.K

instance : IsFiniteMeasure S.μK := isFiniteMeasure_restrict.mpr S.hK.measure_lt_top.ne

/-- `Ẇ[q](x,y) = ∫_{K_*} Φ(x,z) q(z) Φ(z,y) dz`. -/
noncomputable def bW (q : R3 → ℝ) (x y : R3) : ℂ :=
  ∫ z, Phic S.k (embC x) (embC z) * (q z : ℂ) * Phic S.k (embC z) (embC y) ∂S.μK

/-- `Ṁ[q](x,y) = Re(e^{-ik|x-y|} Ẇ[q](x,y))`. -/
noncomputable def bM (q : R3 → ℝ) (x y : R3) : ℝ :=
  (Complex.exp (-(Complex.I * S.k * (‖x - y‖ : ℂ))) * S.bW q x y).re

/-- `Φ(x,·)` is holomorphic and bounded on a complex neighbourhood of `K_*`, uniformly in `x ∈ Γ`, and
continuous in `x`. -/
theorem bn_holo : ∃ η > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S.Γ, ∀ w ∈ Eeta S.K η,
    DifferentiableAt ℂ (fun w => Phic S.k (embC x) w) w ∧ DifferentiableAt ℂ (fun w => Phic S.k w (embC x)) w ∧
    ‖Phic S.k (embC x) w‖ ≤ B ∧ ‖Phic S.k w (embC x)‖ ≤ B ∧
    ContinuousAt (fun x' : R3 => Phic S.k (embC x') w) x ∧ ContinuousAt (fun x' : R3 => Phic S.k w (embC x')) x := by
  obtain ⟨d, hd, hdd⟩ := S.sep
  obtain ⟨Bg, hBg⟩ := S.hΓ.compact.isBounded.exists_norm_le
  obtain ⟨η, hη, hsm⟩ := exists_eta (d0 := d) (CD := |Bg| + |S.R|) hd (by positivity)
  have hdist : ∀ e ∈ S.K, ∀ x ∈ S.Γ, d ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ |Bg| + |S.R| := fun e he x hx => by
    refine ⟨by rw [norm_sub_rev]; exact hdd x hx e (S.hKD he), (norm_sub_le e x).trans ?_⟩
    rw [add_comm (|Bg|)]
    exact add_le_add ((mem_ball_zero_iff.mp (S.hD (S.hKD he))).le.trans (le_abs_self _))
      ((hBg x hx).trans (le_abs_self _))
  have hb := csq_bounds_eta (Er := S.K) (D := S.Γ) hd hη hdist hsm
  refine ⟨η, hη, Real.exp (|S.k| * (3 * (|Bg| + |S.R| + η) ^ 2) ^ (1 / 2 : ℝ)) /
    (4 * Real.pi * (d ^ 2 / 2) ^ (1 / 2 : ℝ)), by positivity, fun x hx w hw => ?_⟩
  obtain ⟨h1, h2⟩ := hb w hw x hx
  have hpos : 0 < (csq (embC x) w).re := lt_of_lt_of_le (by positivity) h1
  have hpos' : 0 < (csq w (embC x)).re := by rw [csq_symm]; exact hpos
  have h1' : d ^ 2 / 2 ≤ (csq w (embC x)).re := by rw [csq_symm]; exact h1
  have h2' : ‖csq w (embC x)‖ ≤ 3 * (|Bg| + |S.R| + η) ^ 2 := by rw [csq_symm]; exact h2
  have hsy : (fun w => Phic S.k (embC x) w) = fun w => Phic S.k w (embC x) := funext fun w => Phic_symm _ _ _
  have hc1 : ContinuousAt (fun x' : R3 => Phic S.k (embC x') w) x :=
    (differentiableAt_Phic S.k hpos).continuousAt.comp (f := embC) embC_cont.continuousAt
  have hsy2 : (fun x' : R3 => Phic S.k w (embC x')) = fun x' : R3 => Phic S.k (embC x') w :=
    funext fun x' => Phic_symm _ _ _
  refine ⟨?_, differentiableAt_Phic S.k hpos', norm_Phic_le S.k (by positivity) h1 h2,
    norm_Phic_le S.k (by positivity) h1' h2', hc1, ?_⟩
  · rw [hsy]; exact differentiableAt_Phic S.k hpos'
  · rw [hsy2]; exact hc1

theorem mem_Eeta_self {z : R3} (hz : z ∈ S.K) {η : ℝ} (hη : 0 < η) : embC z ∈ Eeta S.K η :=
  mem_biUnion hz (mem_ball_self hη)

theorem Phic_meas_snd (k : ℝ) (y : Fin 3 → ℂ) : Measurable fun z : R3 => Phic k y (embC z) := by
  have : (fun z : R3 => Phic k y (embC z)) = fun z : R3 => Phic k (embC z) y := funext fun z => Phic_symm _ _ _
  rw [this]; exact Phic_measurable k y

set_option maxHeartbeats 2000000 in
/-- **lem:born-rank**. -/
theorem born_rank : ∃ C0 C : ℝ, 0 ≤ C0 ∧ 0 ≤ C ∧ ∀ p : ℕ, 1 ≤ p → ∃ (ι : Type) (_ : Fintype ι)
    (Pp : (R3 → ℝ) → ι → ℝ) (w : ι → R3 → R3 → ℂ),
    (Fintype.card ι : ℝ) ≤ C0 * p ^ 3 ∧
    (∀ q₁ q₂ : R3 → ℝ, Integrable q₁ S.μK → Integrable q₂ S.μK → Pp (q₁ + q₂) = Pp q₁ + Pp q₂) ∧
    (∀ (a : ℝ) (q : R3 → ℝ), Pp (a • q) = a • Pp q) ∧
    (∀ i, ContinuousOn (fun e : R3 × R3 => w i e.1 e.2) (S.Γ ×ˢ S.Γ)) ∧
    ∀ q : R3 → ℝ, Integrable q S.μK → ∀ x ∈ S.Γ, ∀ y ∈ S.Γ,
      ‖S.bW q x y - ∑ i, (Pp q i : ℂ) * w i x y‖ ≤ C * (1 / 2) ^ p * ∫ z, |q z| ∂S.μK := by
  classical
  obtain ⟨η, hη, B, hB, HB⟩ := S.bn_holo
  set ρ : ℝ := η / 5 with hρd
  have hρ : 0 < ρ := by positivity
  obtain ⟨n, c, A, hcK, hAm, hAb, hAs⟩ := pieces S.hK (r := ρ / 4) (by positivity)
  refine ⟨2 * n, 28 * B ^ 2, by positivity, by positivity, fun p hp => ?_⟩
  -- nodes and coefficients
  let pt : Fin n → (Fin 3 → Fin p) → (Fin 3 → ℂ) := fun ν κ => embC (c ν) + fun i => nd ρ p (κ i)
  let G : Fin n → (Fin 3 → Fin p) → R3 → R3 → ℂ := fun ν κ x y => Phic S.k (embC x) (pt ν κ) * Phic S.k (pt ν κ) (embC y)
  let χ : Fin n → R3 → ℂ := fun ν z => (((A ν).indicator (fun _ => (1 : ℝ)) z : ℝ) : ℂ)
  let L : Fin n → (Fin 3 → Fin p) → R3 → ℂ := fun ν κ z => ∏ i, ell ρ p (κ i) ((embC z - embC (c ν)) i)
  let mom : Fin n → (Fin 3 → Fin p) → (R3 → ℝ) → ℂ := fun ν κ q => ∫ z, χ ν z * L ν κ z * (q z : ℂ) ∂S.μK
  let ι := Fin n × (Fin 3 → Fin p) × Bool
  let Pp : (R3 → ℝ) → ι → ℝ := fun q j => if j.2.2 then (mom j.1 j.2.1 q).re else (mom j.1 j.2.1 q).im
  let w : ι → R3 → R3 → ℂ := fun j x y => if j.2.2 then G j.1 j.2.1 x y else Complex.I * G j.1 j.2.1 x y
  -- basic properties
  have hpt : ∀ ν κ, pt ν κ ∈ Eeta S.K η := fun ν κ => by
    refine mem_biUnion (hcK ν) ?_
    rw [mem_ball, dist_eq_norm]
    change ‖embC (c ν) + (fun i => nd ρ p (κ i)) - embC (c ν)‖ < η
    rw [add_sub_cancel_left]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hρ.le).mpr fun i => (nd_norm hρ p (κ i)).le) ?_
    rw [hρd]; linarith
  have hχ01 : ∀ ν z, ‖χ ν z‖ ≤ 1 := fun ν z => by
    simp only [χ, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : z ∈ A ν
    · rw [indicator_of_mem h]; simp
    · rw [indicator_of_notMem h]; simp
  have hχL : ∀ ν κ z, ‖χ ν z * L ν κ z‖ ≤ 8 := fun ν κ z => by
    by_cases h : z ∈ A ν
    · have hz : ‖embC z - embC (c ν)‖ ≤ ρ / 4 :=
        (embC_sub_norm z (c ν)).trans (by have := hAb ν h; rw [mem_ball, dist_eq_norm] at this; exact this.le)
      simp only [χ, L, indicator_of_mem h, Complex.ofReal_one, one_mul, norm_prod]
      calc ∏ i, ‖ell ρ p (κ i) ((embC z - embC (c ν)) i)‖ ≤ ∏ _i : Fin 3, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
              ell_le hρ _ ((norm_le_pi_norm _ i).trans hz)
        _ = 8 := by norm_num
    · simp [χ, indicator_of_notMem h]
  have hmeasL : ∀ ν κ, AEStronglyMeasurable (fun z => χ ν z * L ν κ z) S.μK := fun ν κ => by
    refine (Measurable.mul ?_ ?_).aestronglyMeasurable
    · exact Complex.measurable_ofReal.comp ((measurable_const.indicator (hAm ν)))
    · exact (continuous_finsetProd _ fun i _ =>
        (ell_cont ρ p (κ i)).comp ((continuous_apply i).comp (embC_cont.sub continuous_const))).measurable
  have hint : ∀ ν κ (q : R3 → ℝ), Integrable q S.μK → Integrable (fun z => χ ν z * L ν κ z * (q z : ℂ)) S.μK :=
    fun ν κ q hq => (show Integrable (fun z => (q z : ℂ)) S.μK from hq.ofReal).bdd_mul (c := 8) (hmeasL ν κ) (Eventually.of_forall (hχL ν κ))
  refine ⟨ι, inferInstance, Pp, w, ?_, ?_, ?_, ?_, ?_⟩
  · -- count
    simp only [ι, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
    push_cast; nlinarith [sq_nonneg (p : ℝ)]
  · -- additivity
    intro q₁ q₂ h1 h2
    have e : ∀ ν κ, mom ν κ (q₁ + q₂) = mom ν κ q₁ + mom ν κ q₂ := fun ν κ => by
      simp only [mom]
      rw [← integral_add (hint ν κ q₁ h1) (hint ν κ q₂ h2)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Pi.add_apply]; push_cast; ring
    funext j
    simp only [Pp, Pi.add_apply, e]
    split_ifs <;> simp
  · -- homogeneity
    intro a q
    have e : ∀ ν κ, mom ν κ (a • q) = (a : ℂ) * mom ν κ q := fun ν κ => by
      simp only [mom]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    funext j
    simp only [Pp, Pi.smul_apply, smul_eq_mul, e]
    split_ifs <;> simp
  · -- continuity
    intro j
    have hG : ContinuousOn (fun e : R3 × R3 => G j.1 j.2.1 e.1 e.2) (S.Γ ×ˢ S.Γ) := by
      intro e he
      obtain ⟨-, -, -, -, a1, -⟩ := HB e.1 he.1 (pt j.1 j.2.1) (hpt _ _)
      obtain ⟨-, -, -, -, -, a2⟩ := HB e.2 he.2 (pt j.1 j.2.1) (hpt _ _)
      exact ((a1.comp continuousAt_fst).mul (a2.comp continuousAt_snd)).continuousWithinAt
    by_cases hb : j.2.2
    · simp only [w, hb, if_true]; exact hG
    · simp only [w, hb]; exact continuousOn_const.mul hG
  · -- error
    intro q hq x hx y hy
    have hsum : ∑ j, (Pp q j : ℂ) * w j x y = ∑ ν, ∑ κ, mom ν κ q * G ν κ x y := by
      simp only [ι, Fintype.sum_prod_type, Fintype.sum_bool, Pp, w, if_true, Bool.false_eq_true, if_false]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun κ _ => ?_
      conv_rhs => rw [← Complex.re_add_im (mom ν κ q)]
      ring
    have hmomG : ∀ ν κ, mom ν κ q * G ν κ x y = ∫ z, χ ν z * L ν κ z * (q z : ℂ) * G ν κ x y ∂S.μK :=
      fun ν κ => (integral_mul_const _ _).symm
    let Fz : R3 → ℂ := fun z => Phic S.k (embC x) (embC z) * (q z : ℂ) * Phic S.k (embC z) (embC y)
    have hbW : S.bW q x y = ∫ z, Fz z ∂S.μK := rfl
    have hFz : Integrable Fz S.μK := by
      have hb : ∀ᵐ z ∂S.μK, ‖Phic S.k (embC x) (embC z) * Phic S.k (embC z) (embC y)‖ ≤ B * B := by
        filter_upwards [ae_restrict_mem S.hK.measurableSet] with z hz
        obtain ⟨-, -, a1, -, -, -⟩ := HB x hx (embC z) (S.mem_Eeta_self hz hη)
        obtain ⟨-, -, -, a2, -, -⟩ := HB y hy (embC z) (S.mem_Eeta_self hz hη)
        rw [norm_mul]; exact mul_le_mul a1 a2 (norm_nonneg _) hB
      have hm : AEStronglyMeasurable (fun z => Phic S.k (embC x) (embC z) * Phic S.k (embC z) (embC y)) S.μK :=
        ((Phic_meas_snd S.k (embC x)).mul (Phic_measurable S.k (embC y))).aestronglyMeasurable
      have := (show Integrable (fun z => (q z : ℂ)) S.μK from hq.ofReal).bdd_mul (c := B * B) hm hb
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [Fz]; ring
    have hT : ∀ ν κ, Integrable (fun z => χ ν z * L ν κ z * (q z : ℂ) * G ν κ x y) S.μK :=
      fun ν κ => (hint ν κ q hq).mul_const _
    have hT' : Integrable (fun z => ∑ ν, ∑ κ, χ ν z * L ν κ z * (q z : ℂ) * G ν κ x y) S.μK :=
      integrable_finsetSum _ fun ν _ => integrable_finsetSum _ fun κ _ => hT ν κ
    have hsum2 : ∑ ν, ∑ κ, mom ν κ q * G ν κ x y = ∫ z, ∑ ν, ∑ κ, χ ν z * L ν κ z * (q z : ℂ) * G ν κ x y ∂S.μK := by
      simp_rw [hmomG]
      rw [integral_finsetSum _ fun ν _ => integrable_finsetSum _ fun κ _ => hT ν κ]
      exact Finset.sum_congr rfl fun ν _ => (integral_finsetSum _ fun κ _ => hT ν κ).symm
    have hdiff : (∫ z, Fz z ∂S.μK) - ∫ z, ∑ ν, ∑ κ, χ ν z * L ν κ z * (q z : ℂ) * G ν κ x y ∂S.μK =
        ∫ z, (Fz z - ∑ ν, ∑ κ, χ ν z * L ν κ z * (q z : ℂ) * G ν κ x y) ∂S.μK := (integral_sub hFz hT').symm
    rw [hsum, hsum2, hbW, hdiff]
    -- pointwise bound
    set E : ℝ := 4 * (2 ^ 3 - 1) * (B * B) * (1 / 4) ^ p with hE
    have hpw : ∀ᵐ z ∂S.μK, ‖Fz z - ∑ ν, ∑ κ, χ ν z * L ν κ z * (q z : ℂ) * G ν κ x y‖ ≤ E * |q z| := by
      filter_upwards [ae_restrict_mem S.hK.measurableSet] with z hz
      have hblk : ∀ ν, z ∈ A ν → ‖Phic S.k (embC x) (embC z) * Phic S.k (embC z) (embC y) -
          ∑ κ, L ν κ z * G ν κ x y‖ ≤ E := by
        intro ν hzν
        let F : (Fin 3 → ℂ) → ℂ := fun ζ => Phic S.k (embC x) (embC (c ν) + ζ) * Phic S.k (embC (c ν) + ζ) (embC y)
        have hball : ∀ ζ ∈ ball (0 : Fin 3 → ℂ) (5 * ρ), embC (c ν) + ζ ∈ Eeta S.K η := fun ζ hζ => by
          refine mem_biUnion (hcK ν) ?_
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
          rw [mem_ball_zero_iff] at hζ; rw [hρd] at hζ; linarith
        have hFd : DifferentiableOn ℂ F (ball 0 (5 * ρ)) := fun ζ hζ => by
          obtain ⟨a1, -, -, -, -, -⟩ := HB x hx _ (hball ζ hζ)
          obtain ⟨-, a2, -, -, -, -⟩ := HB y hy _ (hball ζ hζ)
          have hs : DifferentiableAt ℂ (fun ζ : Fin 3 → ℂ => embC (c ν) + ζ) ζ :=
            (differentiableAt_const _).add differentiableAt_id
          exact ((a1.comp ζ hs).mul (a2.comp ζ hs)).differentiableWithinAt
        have hFb : ∀ ζ ∈ ball (0 : Fin 3 → ℂ) (5 * ρ), ‖F ζ‖ ≤ B * B := fun ζ hζ => by
          obtain ⟨-, -, a1, -, -, -⟩ := HB x hx _ (hball ζ hζ)
          obtain ⟨-, -, -, a2, -, -⟩ := HB y hy _ (hball ζ hζ)
          simp only [F, norm_mul]; exact mul_le_mul a1 a2 (norm_nonneg _) hB
        have hz : ‖embC z - embC (c ν)‖ ≤ ρ / 4 :=
          (embC_sub_norm z (c ν)).trans (by have := hAb ν hzν; rw [mem_ball, dist_eq_norm] at this; exact this.le)
        have h := interpN hρ p 3 (B * B) (by positivity) F hFd hFb (embC z - embC (c ν)) hz
        have e1 : F (embC z - embC (c ν)) = Phic S.k (embC x) (embC z) * Phic S.k (embC z) (embC y) := by
          simp only [F, add_sub_cancel]
        have e2 : ∑ κ : Fin 3 → Fin p, (∏ i, ell ρ p (κ i) ((embC z - embC (c ν)) i)) * F (fun i => nd ρ p (κ i)) =
            ∑ κ, L ν κ z * G ν κ x y := rfl
        rw [e1, e2] at h
        exact h
      have hχs : ∑ ν, χ ν z = 1 := by
        simp only [χ]; rw [← Complex.ofReal_sum, hAs z hz, Complex.ofReal_one]
      set P := Phic S.k (embC x) (embC z) * Phic S.k (embC z) (embC y) with hP
      have e3 : Fz z - ∑ ν, ∑ κ, χ ν z * L ν κ z * (q z : ℂ) * G ν κ x y =
          ∑ ν, (q z : ℂ) * (χ ν z * (P - ∑ κ, L ν κ z * G ν κ x y)) := by
        have a1 : ∀ ν, (q z : ℂ) * (χ ν z * (P - ∑ κ, L ν κ z * G ν κ x y)) =
            (q z : ℂ) * P * χ ν z - ∑ κ, χ ν z * L ν κ z * (q z : ℂ) * G ν κ x y := fun ν => by
          rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun κ _ => by ring
        rw [Finset.sum_congr rfl fun ν _ => a1 ν, Finset.sum_sub_distrib, ← Finset.mul_sum, hχs]
        simp only [Fz, hP]; ring
      rw [e3]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ ν, ‖(q z : ℂ) * (χ ν z * (P - ∑ κ, L ν κ z * G ν κ x y))‖ ≤
          |q z| * E * (A ν).indicator (fun _ => (1 : ℝ)) z := fun ν => by
        by_cases h : z ∈ A ν
        · simp only [χ, indicator_of_mem h, Complex.ofReal_one, one_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, mul_one]
          exact mul_le_mul_of_nonneg_left (hblk ν h) (abs_nonneg _)
        · simp [χ, indicator_of_notMem h]
      calc _ ≤ ∑ ν, |q z| * E * (A ν).indicator (fun _ => (1 : ℝ)) z := Finset.sum_le_sum fun ν _ => hterm ν
        _ = |q z| * E * ∑ ν, (A ν).indicator (fun _ => (1 : ℝ)) z := by rw [Finset.mul_sum]
        _ = E * |q z| := by rw [hAs z hz]; ring
    have hqi : Integrable (fun z => E * |q z|) S.μK := hq.abs.const_mul E
    refine (norm_integral_le_of_norm_le hqi hpw).trans ?_
    rw [integral_const_mul]
    have hE2 : E ≤ 28 * B ^ 2 * (1 / 2) ^ p := by
      calc E = 28 * B ^ 2 * (1 / 4) ^ p := by rw [hE]; ring
        _ ≤ 28 * B ^ 2 * (1 / 2) ^ p := by gcongr; norm_num
    exact mul_le_mul_of_nonneg_right hE2 (integral_nonneg fun z => abs_nonneg _)

end Setup
end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.born_rank
