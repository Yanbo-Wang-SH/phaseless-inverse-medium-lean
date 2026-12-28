import PaperVerify.IM8TruncA

/-!
# prop:trunc: estimate for a single Fourier mode (in place of (eq:coeff))

**`mode_bound`**: `Λ = 2πκℓ`, `|Λ| ≤ T`. There are an isometry `O` and coefficients `c₁, c₂` (lem:cgo) such that
`|P(κℓ) + Σ c₁(m)P(κℓ−ν_m) + Σ c₂(m)P(κℓ−ν_m) + Σ (c₁⋆c₂)(m)P(κℓ−ν′_m)| ≤ Ce^{CT} sup_{Sh²}|W₁−W₂|`,
`P = 𝓕(q₁−q₂)`. The left side is `∫(q₁−q₂)u₁u₂`.
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace FourierTransform
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace BoundedContinuousFunction ContDiff Topology ComplexConjugate

namespace PaperVerify.IM8

theorem pwE_conj (ν x : E3) : conj (pwE ν x) = pwE (-ν) x := by
  unfold pwE
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
  congr 1; push_cast; ring

theorem eC_prod {X1 X2 Y1 Y2 ξ : E3} (hX : X1 + X2 = -((2 * π) • ξ)) (hY : Y1 + Y2 = 0) (x : E3) :
    eC (mu3 X1 Y1 0) x * eC (mu3 X2 Y2 0) x = pwE (-ξ) x := by
  unfold eC pwE
  rw [← Complex.exp_add, linC_mu3, linC_mu3]
  have h1 : ⟪X1, x⟫ + ⟪X2, x⟫ = -(2 * π * ⟪ξ, x⟫) := by
    rw [← inner_add_left, hX, inner_neg_left, inner_smul_left]; simp
  have h2 : ⟪Y1, x⟫ + ⟪Y2, x⟫ = 0 := by rw [← inner_add_left, hY, inner_zero_left]
  congr 1
  rw [inner_zero_left, inner_neg_left]
  have h1' : ((⟪X1, x⟫ : ℝ) : ℂ) + ((⟪X2, x⟫ : ℝ) : ℂ) = -(2 * π * ((⟪ξ, x⟫ : ℝ) : ℂ)) := by exact_mod_cast h1
  have h2' : ((⟪Y1, x⟫ : ℝ) : ℂ) + ((⟪Y2, x⟫ : ℝ) : ℂ) = 0 := by exact_mod_cast h2
  push_cast
  linear_combination Complex.I * h1' - h2'

theorem series_int {p : E3 → ℂ} (hp : Integrable p) {c : (Fin 3 → ℤ) → ℂ} (hc : Summable fun m => ‖c m‖)
    (ν : (Fin 3 → ℤ) → E3) (ξ : E3) :
    ∫ x, p x * pwE (-ξ) x * ∑' m, c m * pwE (ν m) x = ∑' m, c m * 𝓕 p (ξ - ν m) := by
  have hF : ∀ m, Integrable fun x => c m * (conj (pwE (ξ - ν m) x) * p x) := fun m =>
    (hp.bdd_mul (Complex.continuous_conj.comp (pwE_cont _)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        show ‖conj (pwE (ξ - ν m) x)‖ ≤ 1
        rw [RCLike.norm_conj, pwE_norm])).const_mul _
  have hn : ∀ m, ∫ x, ‖c m * (conj (pwE (ξ - ν m) x) * p x)‖ = ‖c m‖ * ∫ x, ‖p x‖ := fun m => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ‖c m * (conj (pwE (ξ - ν m) x) * p x)‖ = ‖c m‖ * ‖p x‖
    rw [norm_mul, norm_mul, RCLike.norm_conj, pwE_norm, one_mul]
  have h := integral_tsum_of_summable_integral_norm hF (by simp only [hn]; exact hc.mul_right _)
  have e1 : ∀ m, ∫ x, c m * (conj (pwE (ξ - ν m) x) * p x) = c m * 𝓕 p (ξ - ν m) := fun m => by
    rw [integral_const_mul, ← four_pw]
  rw [← tsum_congr e1, h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show p x * pwE (-ξ) x * ∑' m, c m * pwE (ν m) x = ∑' m, c m * (conj (pwE (ξ - ν m) x) * p x)
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [pwE_conj, neg_sub, sub_eq_neg_add, pwE_add]; ring

/-- Uniform class of potentials. -/
structure Pot (K : Set E3) (L : ℝ≥0∞) (q : E3 →ᵇ ℂ) : Prop where
  adm : Adm K q
  real : ∀ x, (q x).im = 0
  bd : ∫⁻ η, ENNReal.ofReal (wg η ^ (2 : ℝ)) * ‖𝓕 (q : E3 → ℂ) η‖ₑ ^ (2 : ℝ) ≤ L

theorem mode_bound {k : ℝ} (hk : 0 < k) {D : Set E3} (hDm : MeasurableSet D) {R : ℝ} (hR : 0 < R)
    (hD : D ⊆ ball 0 R) {K : Set E3} (hK : IsCompact K) (hKD : K ⊆ D) {L : ℝ≥0∞} (hL : L ≠ ⊤) :
    ∃ T0 C : ℝ, 1 ≤ T0 ∧ 0 ≤ C ∧ ∀ q1 q2 : E3 →ᵇ ℂ, Pot K L q1 → Pot K L q2 → ∀ (F T : ℝ), T0 ≤ T →
      (∀ x ∈ shl R, ∀ y ∈ shl R,
        ‖Wq k hDm hD q1 (embC x) (embC y) - Wq k hDm hD q2 (embC x) (embC y)‖ ≤ F) →
      ∀ ξ : E3, ‖(2 * π) • ξ‖ ≤ T →
      ∃ (O : E3 ≃ₗᵢ[ℝ] E3) (c1 c2 : (Fin 3 → ℤ) → ℂ), Sw c1 ≤ ENNReal.ofReal ((C / T) ^ 2) ∧
        Sw c2 ≤ ENNReal.ofReal ((C / T) ^ 2) ∧
        ‖𝓕 (fun x => q1 x - q2 x) ξ +
          ∑' m, c1 m * 𝓕 (fun x => q1 x - q2 x) (ξ - nuS O (1 / (2 * (R + 3))) (1 / (2 * (R + 3)) / 2) m) +
          ∑' m, c2 m * 𝓕 (fun x => q1 x - q2 x) (ξ - nuS O (1 / (2 * (R + 3))) (1 / (2 * (R + 3)) / 2) m) +
          ∑' m, (∑' j, c1 j * c2 (m - j)) *
            𝓕 (fun x => q1 x - q2 x) (ξ - nuS O (1 / (2 * (R + 3))) (1 / (2 * (R + 3))) m)‖ ≤
          C * Real.exp (C * T) * F := by
  have hKR : K ⊆ closedBall 0 (R + 2) := hKD.trans (hD.trans ((ball_subset_ball (by linarith)).trans
    ball_subset_closedBall))
  obtain ⟨T0, Cg, hT0, hCg, hcgo⟩ := cgo_fun (a := R + 3) (ρ := R + 2) (k := k) (by linarith) (by linarith)
    hK hKR hL
  obtain ⟨χ, hχ, hχs, hχ1, hχle, Cχ, hCχ, hcut⟩ := cut_src hR
  set κ := 1 / (2 * (R + 3))
  set vS := (volume (shl R)).toReal
  -- constants
  set B0 := Cg * (3 + |k|)
  have hB0 : 0 ≤ B0 := by positivity
  set A := vS ^ 2 * (Cχ * (1 + 2 * B0)) ^ 2
  have hA : 0 ≤ A := by positivity
  set C := Cg + A + 2 * (R + 3)
  refine ⟨T0, C, hT0, by positivity, fun q1 q2 h1 h2 F T hT hF ξ hξ => ?_⟩
  have hT1 : 1 ≤ T := hT0.trans hT
  have hTp : 0 < T := by linarith
  obtain ⟨O, X1, X2, Y1, Y2, hY1, hY2, o1, o2, n1, n2, hX, bx1, bx2, by1, by2⟩ := zeta_data (k := k) hTp.le hξ
  obtain ⟨c1, hS1, hc1⟩ := hcgo q1 h1.adm h1.bd O X1 Y1 T 1 hT (by norm_num) hY1 o1 n1
  obtain ⟨c2, hS2, hc2⟩ := hcgo q2 h2.adm h2.bd O X2 Y2 T (-1) hT (by norm_num) hY2 o2 n2
  have hCC : Cg ≤ C := by simp only [C]; linarith
  have hSC : ENNReal.ofReal ((Cg / T) ^ 2) ≤ ENNReal.ofReal ((C / T) ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hCC hTp.le) 2)
  refine ⟨O, c1, c2, hS1.trans hSC, hS2.trans hSC, ?_⟩
  obtain ⟨s1, -⟩ := l1_of (by positivity) hS1
  obtain ⟨s2, -⟩ := l1_of (by positivity) hS2
  set ν := nuS O κ (κ / 2)
  set p : E3 → ℂ := fun x => q1 x - q2 x
  have hpc : Continuous p := q1.continuous.sub q2.continuous
  have hpK : ∀ x, x ∉ K → p x = 0 := fun x hx => by
    simp only [p]; rw [h1.adm.supp x hx, h2.adm.supp x hx, sub_zero]
  have hpi : Integrable p := hpc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hpK)
  -- approximation by finite sums
  set G1 : Finset (Fin 3 → ℤ) → E3 → ℂ := fun Fs x => 1 + ∑ m ∈ Fs, c1 m * pwE (ν m) x
  set G2 : Finset (Fin 3 → ℤ) → E3 → ℂ := fun Fs x => 1 + ∑ m ∈ Fs, c2 m * pwE (ν m) x
  set I : Finset (Fin 3 → ℤ) → ℂ := fun Fs => ∫ x, p x * pwE (-ξ) x * (G1 Fs x * G2 Fs x)
  set R1 : E3 → ℂ := fun x => ∑' m, c1 m * pwE (ν m) x
  set R2 : E3 → ℂ := fun x => ∑' m, c2 m * pwE (ν m) x
  have gb : ∀ {c : (Fin 3 → ℤ) → ℂ}, (Summable fun m => ‖c m‖) → ∀ Fs x,
      ‖1 + ∑ m ∈ Fs, c m * pwE (ν m) x‖ ≤ 1 + ∑' m, ‖c m‖ := by
    intro c hc Fs x
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
    simp only [norm_mul, pwE_norm, mul_one]
    exact hc.sum_le_tsum Fs fun _ _ => norm_nonneg _
  have gt : ∀ {c : (Fin 3 → ℤ) → ℂ}, (Summable fun m => ‖c m‖) → ∀ x,
      Tendsto (fun Fs : Finset (Fin 3 → ℤ) => 1 + ∑ m ∈ Fs, c m * pwE (ν m) x) atTop
        (𝓝 (1 + ∑' m, c m * pwE (ν m) x)) := by
    intro c hc x
    have hs : Summable fun m => c m * pwE (ν m) x := Summable.of_norm (by simpa [norm_mul, pwE_norm] using hc)
    have h := hs.hasSum
    rw [HasSum, SummationFilter.unconditional_filter] at h
    exact h.const_add 1
  have hlim : Tendsto I atTop (𝓝 (∫ x, p x * pwE (-ξ) x * ((1 + R1 x) * (1 + R2 x)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖p x‖ * ((1 + ∑' m, ‖c1 m‖) * (1 + ∑' m, ‖c2 m‖))) ?_ ?_ (hpi.norm.mul_const _) ?_
    · refine Eventually.of_forall fun Fs => ?_
      have hg : ∀ c : (Fin 3 → ℤ) → ℂ, Continuous fun x => 1 + ∑ m ∈ Fs, c m * pwE (ν m) x := fun c =>
        continuous_const.add (continuous_finsetSum _ fun m _ => continuous_const.mul (pwE_cont _))
      exact ((hpc.mul (pwE_cont _)).mul ((hg c1).mul (hg c2))).aestronglyMeasurable
    · refine Eventually.of_forall fun Fs => Eventually.of_forall fun x => ?_
      rw [norm_mul, norm_mul, norm_mul, pwE_norm, mul_one]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (gb s1 Fs x) (gb s2 Fs x) (norm_nonneg _)
        ((norm_nonneg _).trans (gb s1 Fs x))) (norm_nonneg _)
    · exact Eventually.of_forall fun x => tendsto_const_nhds.mul ((gt s1 x).mul (gt s2 x))
  -- identity for the limit
  have hJ : ∫ x, p x * pwE (-ξ) x * ((1 + R1 x) * (1 + R2 x)) =
      𝓕 p ξ + ∑' m, c1 m * 𝓕 p (ξ - ν m) + ∑' m, c2 m * 𝓕 p (ξ - ν m) +
        ∑' m, (∑' j, c1 j * c2 (m - j)) * 𝓕 p (ξ - nuS O κ κ m) := by
    set d : (Fin 3 → ℤ) → ℂ := fun m => ∑' j, c1 j * c2 (m - j)
    have hd : Summable fun m => ‖d m‖ := by
      have h3 : Summable fun z : (Fin 3 → ℤ) × (Fin 3 → ℤ) => ‖c1 z.1‖ * ‖c2 z.2‖ :=
        s1.mul_of_nonneg s2 (fun _ => norm_nonneg _) fun _ => norm_nonneg _
      have h4 : Summable fun z : (Fin 3 → ℤ) × (Fin 3 → ℤ) => ‖c1 z.2‖ * ‖c2 (z.1 - z.2)‖ :=
        (shE (Fin 3 → ℤ)).summable_iff.mpr h3
      have h5 := h4.prod
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) h5
      refine tsum_of_norm_bounded (h4.prod_factor m).hasSum fun j => (norm_mul _ _).le
    have hprod : ∀ x, R1 x * R2 x = ∑' m, d m * pwE (nuS O κ κ m) x := fun x =>
      prod_series s1 s2 (e := fun m => pwE (ν m) x) (f := fun m => pwE (ν m) x)
        (g := fun m => pwE (nuS O κ κ m) x) (fun m => pwE_norm _ _) (fun m => pwE_norm _ _) (fun i j => by
          simp only [ν]; rw [← pwE_add, nuS_add, add_halves])
    have hRc : ∀ {c : (Fin 3 → ℤ) → ℂ} (μ : (Fin 3 → ℤ) → E3), (Summable fun m => ‖c m‖) →
        Integrable fun x => p x * pwE (-ξ) x * ∑' m, c m * pwE (μ m) x := by
      intro c μ hc
      have hcont : Continuous fun x => ∑' m, c m * pwE (μ m) x :=
        continuous_tsum (fun m => continuous_const.mul (pwE_cont _)) hc fun m x => by
          rw [norm_mul, pwE_norm, mul_one]
      exact ((hpc.mul (pwE_cont _)).mul hcont).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hK fun x hx => by
          show p x * pwE (-ξ) x * ∑' m, c m * pwE (μ m) x = 0
          rw [hpK x hx, zero_mul, zero_mul])
    have i0 : Integrable fun x => p x * pwE (-ξ) x := (hpc.mul (pwE_cont _)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => by
        show p x * pwE (-ξ) x = 0
        rw [hpK x hx, zero_mul])
    have e1 : ∀ x, p x * pwE (-ξ) x * ((1 + R1 x) * (1 + R2 x)) =
        ((p x * pwE (-ξ) x + p x * pwE (-ξ) x * ∑' m, c1 m * pwE (ν m) x) +
          p x * pwE (-ξ) x * ∑' m, c2 m * pwE (ν m) x) +
          p x * pwE (-ξ) x * ∑' m, d m * pwE (nuS O κ κ m) x := fun x => by
      rw [← hprod x]; simp only [R1, R2]; ring
    simp_rw [e1]
    have j1 := hRc ν s1
    have j2 := hRc ν s2
    have j3 := hRc (nuS O κ κ) hd
    have a1 : ∫ x, ((p x * pwE (-ξ) x + p x * pwE (-ξ) x * ∑' m, c1 m * pwE (ν m) x) +
          p x * pwE (-ξ) x * ∑' m, c2 m * pwE (ν m) x) +
          p x * pwE (-ξ) x * ∑' m, d m * pwE (nuS O κ κ m) x =
        (∫ x, p x * pwE (-ξ) x) + (∫ x, p x * pwE (-ξ) x * ∑' m, c1 m * pwE (ν m) x) +
          (∫ x, p x * pwE (-ξ) x * ∑' m, c2 m * pwE (ν m) x) +
          ∫ x, p x * pwE (-ξ) x * ∑' m, d m * pwE (nuS O κ κ m) x := by
      have k1 : Integrable fun x => p x * pwE (-ξ) x + p x * pwE (-ξ) x * ∑' m, c1 m * pwE (ν m) x := i0.add j1
      have k2 : Integrable fun x => (p x * pwE (-ξ) x + p x * pwE (-ξ) x * ∑' m, c1 m * pwE (ν m) x) +
          p x * pwE (-ξ) x * ∑' m, c2 m * pwE (ν m) x := k1.add j2
      rw [integral_add k2 j3, integral_add k1 j2, integral_add i0 j1]
    rw [a1, series_int hpi s1, series_int hpi s2, series_int hpi hd]
    congr 3
    rw [four_pw]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show p x * pwE (-ξ) x = conj (pwE ξ x) * p x
    rw [pwE_conj]; ring
  rw [← hJ]
  -- estimate
  set U := B0 * T * Real.exp ((R + 2) * T)
  have hU : 0 ≤ U := by positivity
  have hUb : ∀ X Y : E3, ‖X‖ ≤ T + |k| → ‖Y‖ = T →
      Cg * (1 + ‖X‖ + ‖Y‖) * Real.exp ((R + 2) * ‖Y‖) ≤ U := by
    intro X Y hx hy
    rw [hy]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    simp only [B0]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCg
    nlinarith [abs_nonneg k]
  set H := Cχ * (1 + U + U)
  have hH : 0 ≤ H := by positivity
  obtain ⟨Cs, hCs, hpair⟩ := shell_pair hk hDm hR.le hD (q1 := q1) (q2 := q2) h1.real h2.real
    (fun x hx => h1.adm.supp x fun h => hx (hKD h)) (fun x hx => h2.adm.supp x fun h => hx (hKD h))
    (shl_meas R) (shl_fin R) (d := 1) (β := R + 3) one_pos (by linarith) (fun y hy x hx => by
      have g1 := mem_ball_zero_iff.mp (hD hx)
      have g2 : R + 1 ≤ ‖y‖ := by
        have := hy.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
      linarith [norm_sub_norm_le y x])
  have hev : ∀ e : ℝ, 0 < e → e ≤ 1 →
      ‖∫ x, p x * pwE (-ξ) x * ((1 + R1 x) * (1 + R2 x))‖ ≤ vS ^ 2 * (H * H) * F + Cs * ((H + H + e) * e) := by
    intro e he he1
    obtain ⟨F1, hF1⟩ := hc1 e he
    obtain ⟨F2, hF2⟩ := hc2 e he
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [eventually_ge_atTop F1, eventually_ge_atTop F2] with Fs g1 g2
    set u1 := uF X1 Y1 ν c1 Fs
    set u2 := uF X2 Y2 ν c2 Fs
    have b1 : ∀ x ∈ closedBall (0 : E3) (R + 2), ‖Δ u1 x + (k : ℂ) ^ 2 * u1 x + q1 x * u1 x‖ ≤ e ∧ ‖u1 x‖ ≤ U ∧
        ∀ v, ‖fderiv ℝ u1 x v‖ ≤ U * ‖v‖ := fun x hx => by
      obtain ⟨t1, t2, t3⟩ := hF1 Fs g1 x hx
      have hb := hUb X1 Y1 bx1 by1
      exact ⟨t1, t2.trans hb, fun v => (t3 v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩
    have b2 : ∀ x ∈ closedBall (0 : E3) (R + 2), ‖Δ u2 x + (k : ℂ) ^ 2 * u2 x + q2 x * u2 x‖ ≤ e ∧ ‖u2 x‖ ≤ U ∧
        ∀ v, ‖fderiv ℝ u2 x v‖ ≤ U * ‖v‖ := fun x hx => by
      obtain ⟨t1, t2, t3⟩ := hF2 Fs g2 x hx
      have hb := hUb X2 Y2 bx2 by2
      exact ⟨t1, t2.trans hb, fun v => (t3 v).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩
    obtain ⟨d1, d1'⟩ := hcut k q1 u1 e U U uF_smooth he.le hU hU b1
    obtain ⟨d2, d2'⟩ := hcut k q2 u2 e U U uF_smooth he.le hU hU b2
    have hHe : Cχ * (e + U + U) ≤ H := mul_le_mul_of_nonneg_left (by linarith) hCχ
    have hts : ∀ u : E3 → ℂ, tsupport (fun y => χ y * u y) ⊆ ball 0 (R + 3) := fun u =>
      tsupport_mul_subset_left.trans (hχs.trans (closedBall_subset_ball (by linarith)))
    have hfin := hpair (fun y => χ y * u1 y) (fun y => χ y * u2 y) H H e F (hχ.mul uF_smooth) (hχ.mul uF_smooth)
      (hts u1) (hts u2) hH hH he.le (fun x _ => (d1 x).trans hHe) d1' (fun x _ => (d2 x).trans hHe) d2' hF
    refine le_trans (le_of_eq ?_) hfin
    congr 1
    show ∫ x, p x * pwE (-ξ) x * (G1 Fs x * G2 Fs x) = _
    have hzero : ∀ x, x ∉ D → p x * (χ x * u1 x * (χ x * u2 x)) = 0 := fun x hx => by
      rw [hpK x fun h => hx (hKD h), zero_mul]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show p x * pwE (-ξ) x * (G1 Fs x * G2 Fs x) = p x * (χ x * u1 x * (χ x * u2 x))
    by_cases hx : x ∈ K
    · have hx1 : χ x = 1 := hχ1 x (ball_subset_closedBall (ball_subset_ball (by linarith) (hD (hKD hx))))
      have hY0 : Y1 + Y2 = 0 := by rw [hY1, hY2]; module
      rw [hx1, one_mul, one_mul]
      simp only [u1, u2]
      rw [uF_eq, uF_eq, ← eC_prod hX hY0 x]; ring
    · rw [hpK x hx]; ring
  have hFin : ‖∫ x, p x * pwE (-ξ) x * ((1 + R1 x) * (1 + R2 x))‖ ≤ vS ^ 2 * (H * H) * F := by
    have hc : Tendsto (fun e : ℝ => vS ^ 2 * (H * H) * F + Cs * ((H + H + e) * e)) (𝓝[>] 0)
        (𝓝 (vS ^ 2 * (H * H) * F + Cs * ((H + H + 0) * 0))) := by
      have : Continuous fun e : ℝ => vS ^ 2 * (H * H) * F + Cs * ((H + H + e) * e) := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 := ge_of_tendsto hc (by
      filter_upwards [Ioc_mem_nhdsGT one_pos] with e he
      exact hev e he.1 he.2)
    simpa using h3
  refine hFin.trans ?_
  -- constants
  have hF0 : 0 ≤ F := by
    have hne : (shl R).Nonempty := ⟨(R + 3 / 2) • ee, by
      have hn : ‖(R + 3 / 2) • ee‖ = R + 3 / 2 := by
        rw [norm_smul, ee_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      constructor
      · rw [mem_closedBall_zero_iff, hn]; linarith
      · rw [mem_ball_zero_iff, hn]; linarith⟩
    obtain ⟨x, hx⟩ := hne
    exact (norm_nonneg _).trans (hF x hx x hx)
  refine mul_le_mul_of_nonneg_right ?_ hF0
  set Ex := Real.exp ((R + 3) * T)
  have hEx1 : 1 ≤ Ex := Real.one_le_exp (by positivity)
  have hTE : T * Real.exp ((R + 2) * T) ≤ Ex := by
    simp only [Ex]
    rw [show (R + 3) * T = T + (R + 2) * T by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp T]) (Real.exp_pos _).le
  have hUE : U ≤ B0 * Ex := by
    simp only [U]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hTE hB0
  have hHE : H ≤ Cχ * (1 + 2 * B0) * Ex := by
    simp only [H]; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCχ
    nlinarith
  have h4 : vS ^ 2 * (H * H) ≤ A * (Ex * Ex) := by
    have h5 : H * H ≤ (Cχ * (1 + 2 * B0) * Ex) * (Cχ * (1 + 2 * B0) * Ex) := mul_le_mul hHE hHE hH (by positivity)
    calc _ ≤ vS ^ 2 * ((Cχ * (1 + 2 * B0) * Ex) * (Cχ * (1 + 2 * B0) * Ex)) :=
          mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ = _ := by simp only [A]; ring
  have h6 : Ex * Ex = Real.exp (2 * (R + 3) * T) := by
    simp only [Ex]; rw [← Real.exp_add]; congr 1; ring
  rw [h6] at h4
  refine h4.trans (mul_le_mul (by simp only [C]; linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (by positivity))
  exact mul_le_mul_of_nonneg_right (by simp only [C]; linarith) hTp.le

end PaperVerify.IM8

#print axioms PaperVerify.IM8.mode_bound
