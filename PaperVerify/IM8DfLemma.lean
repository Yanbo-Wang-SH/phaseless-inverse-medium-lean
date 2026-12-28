import PaperVerify.IM8DfModel
import PaperVerify.IM8VolDeriv

/-!
# lem:diff (Polynomial differentiation)

Notation, corresponding to `ss:vol` in the paper:
* `𝔄`: bounded operators on `L²(B_R)`; `G = V + iW`; `F_j(K) = Re Λ_j(K(1-GK)⁻¹)`, `Λ_j(T) = tr(M_jHᵗTH)`;
* `𝔛 = ℋ_b ⊕ Sym_d`, `κ : 𝔛 → 𝔄`, `κ(x′,Y′) = x′ + βH_bY′H_bᵗ`; `𝔈 = 𝔛 ⊕ ℝ^{k}`, the `j`-th column of `𝒜` is
  `Acol j` (`Acol_inner`: `⟪𝒜ε_j, (ξ,c)⟫ = dF_j[κξ] + λc_j`); `Vol = √det(𝒜ᵗ𝒜)`;
* `𝔓 ∋ (v,x,Y)`, `em : 𝔓 → 𝔄`, `K = Kt + em p`, where `Kt` is the remaining part for fixed `t`;
  `𝔹 = 𝔹_v×𝔹_x×𝔹_Y`; `V_*(t) = sup_{p ∈ 𝔹} Vol`.

**`lem_diff`**: the constants depend only on `C, a, c₀`; for `n ≥ n₀`, `k ≤ 2n⁴` and any segment in `𝔹` of length
`0 < h ≤ 1`, the `j`-th arc length derivative of the exterior product is `≤ C′n^{C′}h^{-j}V_*(t)` (`j = 1, 2`,
endpoints included), and the same holds for the first derivative of `𝒱`.
**`lem_diff_frame`**: the same for determinants with fixed `(f_i, ν_{ij})` (an orthonormal frame `e_i`, where one
column may be replaced by `∂_tF` or `D_YF[Y′]`), with `V_*` replaced by any `M ≥ e^{-n⁸}`.
-/

open Set

namespace PaperVerify.IM8

variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]
variable {𝔛 : Type*} [NormedAddCommGroup 𝔛] [InnerProductSpace ℝ 𝔛] [CompleteSpace 𝔛]

abbrev EE (𝔛 : Type*) (k : ℕ) := WithLp 2 (𝔛 × EuclideanSpace ℝ (Fin k))

noncomputable def kE {k : ℕ} (κ : 𝔛 →L[ℝ] 𝔄) : EE 𝔛 k →L[ℝ] 𝔄 :=
  κ.comp (WithLp.fstL 2 ℝ 𝔛 (EuclideanSpace ℝ (Fin k)))

noncomputable def mE {k : ℕ} (lam : ℝ) (j : Fin k) : EE 𝔛 k →L[ℝ] ℝ :=
  lam • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp
    (WithLp.sndL 2 ℝ 𝔛 (EuclideanSpace ℝ (Fin k)))

theorem kE_apply {k : ℕ} (κ : 𝔛 →L[ℝ] 𝔄) (e : EE 𝔛 k) : kE κ e = κ e.fst := rfl
theorem mE_apply {k : ℕ} (lam : ℝ) (j : Fin k) (e : EE 𝔛 k) : mE lam j e = lam * e.snd j := rfl

theorem fst_le {k : ℕ} (e : EE 𝔛 k) : ‖e.fst‖ ≤ ‖e‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 e
  exact le_of_sq_le_sq (by rw [h]; nlinarith [sq_nonneg ‖e.snd‖]) (norm_nonneg _)

theorem snd_le {k : ℕ} (e : EE 𝔛 k) : ‖e.snd‖ ≤ ‖e‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 e
  exact le_of_sq_le_sq (by rw [h]; nlinarith [sq_nonneg ‖e.fst‖]) (norm_nonneg _)

theorem kE_norm {k : ℕ} (κ : 𝔛 →L[ℝ] 𝔄) : ‖(kE κ : EE 𝔛 k →L[ℝ] 𝔄)‖ ≤ ‖κ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun e =>
    (κ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (fst_le e) (norm_nonneg _))

theorem mE_norm {k : ℕ} {lam : ℝ} (hl : 0 ≤ lam) (j : Fin k) : ‖(mE lam j : EE 𝔛 k →L[ℝ] ℝ)‖ ≤ lam := by
  refine ContinuousLinearMap.opNorm_le_bound _ hl fun e => ?_
  rw [mE_apply, norm_mul, Real.norm_eq_abs lam, abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ _).trans (snd_le e)) hl

/-- The `j`-th column of `𝒜`. -/
noncomputable def Acol {k : ℕ} (G : 𝔄) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) (lam : ℝ) (K : 𝔄) (j : Fin k) :
    EE 𝔛 k := acol G (Λ j) (kE κ) (mE lam j) K

theorem Acol_inner {k : ℕ} (G : 𝔄) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) (lam : ℝ) (K : 𝔄) (j : Fin k)
    (e : EE 𝔛 k) : inner ℝ (Acol G Λ κ lam K j) e = (Λ j (dTn G K (κ e.fst))).re + lam * e.snd j := by
  rw [Acol, acol_inner, kE_apply, mE_apply]

/-- `𝒱 = √det(𝒜ᵗ𝒜)`. -/
noncomputable def Vol {k : ℕ} (G : 𝔄) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) (lam : ℝ) (K : 𝔄) : ℝ :=
  Real.sqrt (Matrix.det (Matrix.gram ℝ (Acol G Λ κ lam K)))

/-- The two components of a column. -/
theorem Acol_snd {k : ℕ} (G : 𝔄) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) (lam : ℝ) (K : 𝔄) (i j : Fin k) :
    (Acol G Λ κ lam K j).snd i = if i = j then lam else 0 := by
  have h := Acol_inner G Λ κ lam K j (WithLp.toLp 2 (0, EuclideanSpace.single i 1))
  rw [WithLp.prod_inner_apply] at h
  have h2 : (Λ j (dTn G K (κ (WithLp.toLp 2 ((0 : 𝔛), EuclideanSpace.single i (1 : ℝ))).fst))).re = 0 := by
    have : κ (WithLp.toLp 2 ((0 : 𝔛), EuclideanSpace.single i (1 : ℝ))).fst = 0 := map_zero κ
    rw [this]; simp [dTn]
  rw [h2] at h
  have h3 : inner ℝ (Acol G Λ κ lam K j).fst (0 : 𝔛) = 0 := inner_zero_right _
  have h4 : inner ℝ (Acol G Λ κ lam K j).snd (EuclideanSpace.single i (1 : ℝ)) = (Acol G Λ κ lam K j).snd i := by
    rw [EuclideanSpace.inner_single_right]; simp
  have h5 : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin k)) j = if i = j then 1 else 0 := by
    simp [Pi.single_apply, eq_comm]
  have h6 : (Acol G Λ κ lam K j).snd i = 0 + lam * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin k)) j := by
    change inner ℝ (Acol G Λ κ lam K j).fst (0 : 𝔛) + inner ℝ (Acol G Λ κ lam K j).snd (EuclideanSpace.single i (1 : ℝ)) =
      0 + lam * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin k)) j at h
    rw [h3, zero_add, h4] at h
    exact h
  rw [h6, h5]; split_ifs <;> simp

/-- `𝒱 ≥ λ^k`. -/
theorem Vol_ge {k : ℕ} (G : 𝔄) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) {lam : ℝ} (hl : 0 < lam) (K : 𝔄) :
    lam ^ k ≤ Vol G Λ κ lam K := by
  have hg : Matrix.gram ℝ (Acol G Λ κ lam K) =
      Matrix.gram ℝ (fun j => (Acol G Λ κ lam K j).fst) + lam ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    rw [Matrix.add_apply, Matrix.gram_apply, Matrix.gram_apply, WithLp.prod_inner_apply]
    congr 1
    change inner ℝ (Acol G Λ κ lam K i).snd (Acol G Λ κ lam K j).snd = _
    rw [PiLp.inner_apply]
    simp only [Acol_snd, Matrix.smul_apply, Matrix.one_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  have hP : (Matrix.gram ℝ (fun j => (Acol G Λ κ lam K j).fst)).PosSemidef := Matrix.posSemidef_gram ℝ _
  have hXd : (lam ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have hYd := Matrix.PosDef.posSemidef_add hP hXd
  have h := det_mono hXd.posSemidef hYd.posSemidef hYd.det_pos.ne' (by rw [add_sub_cancel_right]; exact hP)
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h
  rw [Vol, hg]
  rw [← pow_mul, mul_comm, pow_mul] at h
  calc lam ^ k = Real.sqrt ((lam ^ k) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h

theorem ew_Vol {k : ℕ} {ι : Type*} (b : HilbertBasis ι ℝ (EE 𝔛 k)) (G : 𝔄) (Λ : Fin k → 𝔄 →L[ℂ] ℂ)
    (κ : 𝔛 →L[ℝ] 𝔄) (lam : ℝ) (K : 𝔄) : ‖ew b (Acol G Λ κ lam K)‖ = Vol G Λ κ lam K := ew_norm b _

theorem Acol_norm {k : ℕ} {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) {lam : ℝ}
    (hl : 0 ≤ lam) (j : Fin k) : ‖Acol G Λ κ lam K j‖ ≤ 4 * ‖Λ j‖ * ‖κ‖ + lam := by
  rw [Acol, acol, rz_norm]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.reCLM_norm, one_mul]
  refine (cps_norm h _ _ _).trans ?_
  gcongr
  · exact kE_norm κ
  · exact mE_norm hl j

theorem Vol_le {k : ℕ} {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) {lam D : ℝ}
    (hl : 0 ≤ lam) (hD : ∀ j, 4 * ‖Λ j‖ * ‖κ‖ + lam ≤ D) : Vol G Λ κ lam K ≤ k.factorial * D ^ k := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ (EE 𝔛 k)
  rw [← ew_Vol b, ew]
  refine (wdg_norm_le _).trans ?_
  gcongr
  calc ∏ j, ‖cJ b (Acol G Λ κ lam K j)‖ ≤ ∏ _j : Fin k, D :=
        by
          gcongr with j _
          rw [cJ_norm]; exact (Acol_norm h Λ κ hl j).trans (hD j)
    _ = D ^ k := by simp

/-- Scales: for `n` large, `k!(C₁n^{a₁})^k ≤ exp(n⁹)` and `e^{-c₀nk/4} ≥ e^{-n⁸}`. -/
theorem df_scale (C₁ : ℝ) (hC : 1 ≤ C₁) (a₁ : ℕ) (c₀ : ℝ) (hc : 0 ≤ c₀) : ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    (k.factorial : ℝ) * (C₁ * (n : ℝ) ^ a₁) ^ k ≤ Real.exp ((n : ℝ) ^ 9) ∧
      Real.exp (-(n : ℝ) ^ 8) ≤ Real.exp (-(c₀ * n / 4)) ^ k := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, x ^ (a₁ + 4) / Real.exp x ≤ 1 / (2 * C₁) := by
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (a₁ + 4)
    have h2 := h.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * C₁)))
    filter_upwards [h2] with x hx
    rw [Real.exp_neg, ← div_eq_mul_inv] at hx; exact hx.le
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h1
  refine ⟨max 3 (max ⌈X⌉₊ ⌈c₀⌉₊), le_max_left _ _, fun n hn k hk => ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hnX : X ≤ n := (Nat.le_ceil X).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hnc : c₀ ≤ n := (Nat.le_ceil c₀).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hk' : (k : ℝ) ≤ 2 * (n : ℝ) ^ 4 := by exact_mod_cast hk
  have h5 : 2 * (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 8 := by
    have : (2 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    calc 2 * (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 5 := by gcongr
      _ = _ := by ring
  constructor
  · have h2 : (2 * (n : ℝ) ^ 4) * (C₁ * (n : ℝ) ^ a₁) ≤ Real.exp n := by
      have h3 := hX n hnX
      rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)] at h3
      calc _ = (n : ℝ) ^ (a₁ + 4) * (2 * C₁) := by ring
        _ ≤ _ := by linarith
    have hkf : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    calc (k.factorial : ℝ) * (C₁ * (n : ℝ) ^ a₁) ^ k ≤ (k : ℝ) ^ k * (C₁ * (n : ℝ) ^ a₁) ^ k := by gcongr
      _ = ((k : ℝ) * (C₁ * (n : ℝ) ^ a₁)) ^ k := (mul_pow _ _ _).symm
      _ ≤ (Real.exp n) ^ k := by
          gcongr
          refine le_trans ?_ h2
          gcongr
      _ = Real.exp (k * n) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp ((n : ℝ) ^ 9) := by
          apply Real.exp_le_exp.mpr
          have : (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
          calc (k : ℝ) * n ≤ (2 * (n : ℝ) ^ 4) * n := by gcongr
            _ = 2 * (n : ℝ) ^ 5 := by ring
            _ ≤ _ := by linarith
  · rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h6 : (k : ℝ) * (c₀ * n / 4) ≤ (n : ℝ) ^ 8 := by
      calc (k : ℝ) * (c₀ * n / 4) ≤ (2 * (n : ℝ) ^ 4) * (n * n / 4) := by gcongr
        _ = (n : ℝ) ^ 6 / 2 := by ring
        _ ≤ (n : ℝ) ^ 8 := by
            have : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
            have : (0 : ℝ) ≤ (n : ℝ) ^ 6 := by positivity
            linarith
    linarith

/-- **lem:diff, exterior product and `𝒱`**. -/
theorem lem_diff (C : ℝ) (hC : 1 ≤ C) (a : ℕ) (c₀ : ℝ) (hc : 0 ≤ c₀) : ∃ (C' : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ {𝔄 𝔛 𝔓 ι : Type*} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]
      [NormedAddCommGroup 𝔛] [InnerProductSpace ℝ 𝔛] [CompleteSpace 𝔛] [NormedAddCommGroup 𝔓] [NormedSpace ℝ 𝔓]
      (b : HilbertBasis ι ℝ (EE 𝔛 k)) (G Kt : 𝔄) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) (em : 𝔓 →L[ℝ] 𝔄)
      (𝔹 : Set 𝔓) (lam : ℝ), lam = Real.exp (-(c₀ * n / 4)) → ‖G‖ ≤ C → ‖em‖ ≤ C → (∀ j, ‖Λ j‖ ≤ C * (n : ℝ) ^ a) →
      ‖κ‖ ≤ C * (n : ℝ) ^ a → (∀ p ∈ 𝔹, ‖Kt + em p‖ * ‖G‖ ≤ 1 / 4) →
      ∀ (p₀ e : 𝔓) (h : ℝ), ‖e‖ = 1 → 0 < h → h ≤ 1 → (∀ s ∈ Icc (0 : ℝ) h, p₀ + s • e ∈ 𝔹) →
      ∀ s ∈ Icc (0 : ℝ) h, ∀ (w : ℝ → L2C (Fin k → ι)) (V : ℝ → ℝ) (Vs : ℝ),
        (w = fun s => ew b (Acol G Λ κ lam (Kt + em (p₀ + s • e)))) →
        (V = fun s => Vol G Λ κ lam (Kt + em (p₀ + s • e))) →
        Vs = sSup ((fun p => Vol G Λ κ lam (Kt + em p)) '' 𝔹) →
        DifferentiableAt ℝ w s ∧ DifferentiableAt ℝ (deriv w) s ∧
        ‖deriv w s‖ ≤ C' * (n : ℝ) ^ 40 * h⁻¹ * Vs ∧ ‖deriv (deriv w) s‖ ≤ C' * (n : ℝ) ^ 40 * (h⁻¹) ^ 2 * Vs ∧
        DifferentiableAt ℝ V s ∧ |deriv V s| ≤ C' * (n : ℝ) ^ 40 * h⁻¹ * Vs := by
  obtain ⟨n₀, hn₀, hsc⟩ := df_scale (10 * C ^ 2) (by nlinarith) (2 * a) c₀ hc
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = 1 / (4 * C ^ 2) := ⟨_, rfl⟩
  have hC2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρdef, div_le_one (by positivity)]; linarith
  refine ⟨1200 / ρ ^ 2, n₀, ?_⟩
  intro n hn k hk 𝔄 𝔛 𝔓 ι _ _ _ _ _ _ _ _ _ b G Kt Λ κ em 𝔹 lam hlam hG hem hΛ hκ hK p₀ e h he hh hh1 hseg s hs w V Vs hw hV hVs
  obtain ⟨hB, hL⟩ := hsc n hn k hk
  have hn3 : 3 ≤ n := hn₀.trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl0 : 0 < lam := by rw [hlam]; exact Real.exp_pos _
  have hl1 : lam ≤ 1 := by
    rw [hlam, Real.exp_le_one_iff]
    have : 0 ≤ c₀ * n / 4 := by positivity
    linarith
  have hna : (1 : ℝ) ≤ (n : ℝ) ^ (2 * a) := one_le_pow₀ hn1
  have hprod : ∀ j, ‖Λ j‖ * ‖κ‖ ≤ C ^ 2 * (n : ℝ) ^ (2 * a) := by
    intro j
    calc ‖Λ j‖ * ‖κ‖ ≤ (C * (n : ℝ) ^ a) * (C * (n : ℝ) ^ a) := by gcongr; exact hΛ j
      _ = _ := by ring
  have hnn : (1 : ℝ) ≤ C ^ 2 * (n : ℝ) ^ (2 * a) := by nlinarith
  have hD : ∀ j, 2 * (4 * ‖Λ j‖ * ‖(kE κ : EE 𝔛 k →L[ℝ] 𝔄)‖ + ‖(mE lam j : EE 𝔛 k →L[ℝ] ℝ)‖) ≤
      10 * C ^ 2 * (n : ℝ) ^ (2 * a) := by
    intro j
    have h1 := hprod j
    have h2 : ‖Λ j‖ * ‖(kE κ : EE 𝔛 k →L[ℝ] 𝔄)‖ ≤ ‖Λ j‖ * ‖κ‖ := by gcongr; exact kE_norm κ
    have h3 := mE_norm (𝔛 := 𝔛) hl0.le j
    linarith
  have hD' : ∀ j, 4 * ‖Λ j‖ * ‖κ‖ + lam ≤ 10 * C ^ 2 * (n : ℝ) ^ (2 * a) := by
    intro j; have := hprod j; linarith
  have hKs : ∀ s : ℝ, Kt + em (p₀ + s • e) = (Kt + em p₀) + (s : ℂ) • em e := by
    intro s; rw [map_add, map_smul, Complex.coe_smul, add_assoc]
  have hbdd : BddAbove ((fun p => Vol G Λ κ lam (Kt + em p)) '' 𝔹) := by
    refine ⟨(k.factorial : ℝ) * (10 * C ^ 2 * (n : ℝ) ^ (2 * a)) ^ k, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact Vol_le ((hK p hp).trans (by norm_num)) Λ κ hl0.le hD'
  have hle : ∀ p ∈ 𝔹, Vol G Λ κ lam (Kt + em p) ≤ Vs := by
    intro p hp; rw [hVs]; exact le_csSup hbdd ⟨p, hp, rfl⟩
  have hMn : Real.exp (-(n : ℝ) ^ 8) ≤ Vs := by
    refine hL.trans ?_
    rw [← hlam]
    exact (Vol_ge G Λ κ hl0 _).trans (hle _ (hseg 0 ⟨le_rfl, hh.le⟩))
  have hVs0 : 0 < Vs := (Real.exp_pos _).trans_le hMn
  have hwV : ∀ s, ‖w s‖ = V s := by intro s; rw [hw, hV]; exact ew_Vol b G Λ κ lam _
  have hKe : ‖em e‖ * ‖G‖ * ρ ≤ 1 / 4 := by
    have h1 : ‖em e‖ ≤ C := by have := em.le_opNorm e; rw [he, mul_one] at this; exact this.trans hem
    calc ‖em e‖ * ‖G‖ * ρ ≤ C * C * ρ := by gcongr
      _ = 1 / 4 := by rw [hρdef]; field_simp
  have key := df_wedge b (G := G) (K₀ := Kt + em p₀) (Ke := em e) (Λ := Λ) (κ := kE κ) (μ := mE lam) (M := Vs) (s := s)
    hρ hρ1 hn3 hh hh1 (by positivity) hD (fun s hs => by rw [← hKs]; exact hK _ (hseg s hs)) hKe hB hMn (w := w)
    (fun s => by rw [hw, ← hKs]; rfl) (fun s hs => by rw [hwV, hV]; exact hle _ (hseg s hs)) hs
  obtain ⟨k1, k2, k3, k4⟩ := key
  have hhi : 0 < h⁻¹ := inv_pos.mpr hh
  have hc1 : 64 * (n : ℝ) ^ 20 / ρ * h⁻¹ * Vs ≤ 1200 / ρ ^ 2 * (n : ℝ) ^ 40 * h⁻¹ * Vs := by
    gcongr ?_ * _ * _
    have h1 : (n : ℝ) ^ 20 ≤ (n : ℝ) ^ 40 := pow_le_pow_right₀ hn1 (by norm_num)
    have h2 : 1 / ρ ≤ 1 / ρ ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc 64 * (n : ℝ) ^ 20 / ρ = 64 * (n : ℝ) ^ 20 * (1 / ρ) := by ring
      _ ≤ 1200 * (n : ℝ) ^ 40 * (1 / ρ ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  have hw0 : w s ≠ 0 := by
    have h1 : 0 < V s := by rw [hV]; exact (by positivity : 0 < lam ^ k).trans_le (Vol_ge G Λ κ hl0 _)
    rw [← norm_pos_iff, hwV]; exact h1
  have hVd : DifferentiableAt ℝ V s := by
    have h1 : V = fun s => ‖w s‖ := funext fun s => (hwV s).symm
    rw [h1]
    exact DifferentiableAt.norm ℂ k1 hw0
  refine ⟨k1, k2, k3.trans hc1, k4.trans (le_of_eq (by ring)), hVd, ?_⟩
  have h1 : HasDerivAt (fun s => ‖w s‖) (deriv V s) s := by
    rw [show (fun s => ‖w s‖) = V from funext hwV]; exact hVd.hasDerivAt
  exact (norm_deriv_le h1 k1.hasDerivAt).trans (k3.trans hc1)

/-- **lem:diff, frame determinants**: `(f_i, ν_{ij})` equal to `(κ e_i, λ(e_i)_j)` is the fixed frame `e_i`; one row
may be replaced by `f = ∂_tK` (`∂_tF`) or `f = H_bY′H_bᵗ` (`D_YF[Y′]`), with `ν = 0`. -/
theorem lem_diff_frame (C : ℝ) (hC : 1 ≤ C) (a : ℕ) : ∃ (C' : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ {𝔄 𝔓 : Type*} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]
      [NormedAddCommGroup 𝔓] [NormedSpace ℝ 𝔓] (G Kt : 𝔄) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (em : 𝔓 →L[ℝ] 𝔄)
      (f : Fin k → 𝔄) (ν : Fin k → Fin k → ℝ), ‖G‖ ≤ C → ‖em‖ ≤ C → (∀ j, ‖Λ j‖ ≤ C * (n : ℝ) ^ a) →
      (∀ i, ‖f i‖ ≤ C * (n : ℝ) ^ a) → (∀ i j, |ν i j| ≤ 1) →
      ∀ (p₀ e : 𝔓) (h : ℝ), ‖e‖ = 1 → 0 < h → h ≤ 1 →
      (∀ s ∈ Icc (0 : ℝ) h, ‖Kt + em (p₀ + s • e)‖ * ‖G‖ ≤ 1 / 4) →
      ∀ (g : ℝ → ℝ) (M : ℝ), (g = fun s => Matrix.det (Matrix.of fun i j =>
        (Λ j (dTn G (Kt + em (p₀ + s • e)) (f i))).re + ν i j)) →
        Real.exp (-(n : ℝ) ^ 8) ≤ M → (∀ s ∈ Icc (0 : ℝ) h, |g s| ≤ M) → ∀ s ∈ Icc (0 : ℝ) h,
        DifferentiableAt ℝ g s ∧ DifferentiableAt ℝ (deriv g) s ∧
        |deriv g s| ≤ C' * (n : ℝ) ^ 40 * h⁻¹ * M ∧ |deriv (deriv g) s| ≤ C' * (n : ℝ) ^ 40 * (h⁻¹) ^ 2 * M := by
  obtain ⟨n₀, hn₀, hsc⟩ := df_scale (10 * C ^ 2) (by nlinarith) (2 * a) 0 le_rfl
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = 1 / (4 * C ^ 2) := ⟨_, rfl⟩
  have hC2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρ1 : ρ ≤ 1 := by rw [hρdef, div_le_one (by positivity)]; linarith
  refine ⟨1200 / ρ ^ 2, n₀, ?_⟩
  intro n hn k hk 𝔄 𝔓 _ _ _ _ _ _ G Kt Λ em f ν hG hem hΛ hf hν p₀ e h he hh hh1 hK g M hg hMn hM s hs
  obtain ⟨hB, -⟩ := hsc n hn k hk
  have hn3 : 3 ≤ n := hn₀.trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hna : (1 : ℝ) ≤ (n : ℝ) ^ (2 * a) := one_le_pow₀ hn1
  have hnn : (1 : ℝ) ≤ C ^ 2 * (n : ℝ) ^ (2 * a) := by nlinarith
  have hD : ∀ i j, 4 * ‖Λ j‖ * ‖f i‖ + |ν i j| ≤ 10 * C ^ 2 * (n : ℝ) ^ (2 * a) := by
    intro i j
    have h1 : ‖Λ j‖ * ‖f i‖ ≤ C ^ 2 * (n : ℝ) ^ (2 * a) := by
      calc ‖Λ j‖ * ‖f i‖ ≤ (C * (n : ℝ) ^ a) * (C * (n : ℝ) ^ a) := by gcongr; exacts [hΛ j, hf i]
        _ = _ := by ring
    have h2 := hν i j
    linarith
  have hKs : ∀ s : ℝ, Kt + em (p₀ + s • e) = (Kt + em p₀) + (s : ℂ) • em e := by
    intro s; rw [map_add, map_smul, Complex.coe_smul, add_assoc]
  have hKe : ‖em e‖ * ‖G‖ * ρ ≤ 1 / 4 := by
    have h1 : ‖em e‖ ≤ C := by have := em.le_opNorm e; rw [he, mul_one] at this; exact this.trans hem
    calc ‖em e‖ * ‖G‖ * ρ ≤ C * C * ρ := by gcongr
      _ = 1 / 4 := by rw [hρdef]; field_simp
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hMn
  obtain ⟨k1, k2, k3, k4⟩ := df_det (G := G) (K₀ := Kt + em p₀) (Ke := em e) (Λ := Λ) (f := f) (ν := ν) (M := M) (s := s)
    hρ hρ1 hn3 hh hh1 (by positivity) hD (fun s hs => by rw [← hKs]; exact hK _ hs) hKe hB hMn (g := g)
    (fun s => by rw [hg, ← hKs]) hM hs
  have hhi : 0 < h⁻¹ := inv_pos.mpr hh
  refine ⟨k1, k2, k3.trans ?_, k4.trans (le_of_eq (by ring))⟩
  gcongr ?_ * _ * _
  have h1 : (n : ℝ) ^ 20 ≤ (n : ℝ) ^ 40 := pow_le_pow_right₀ hn1 (by norm_num)
  have h2 : 1 / ρ ≤ 1 / ρ ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  calc 64 * (n : ℝ) ^ 20 / ρ = 64 * (n : ℝ) ^ 20 * (1 / ρ) := by ring
    _ ≤ 1200 * (n : ℝ) ^ 40 * (1 / ρ ^ 2) := by gcongr; norm_num
    _ = _ := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.lem_diff
#print axioms PaperVerify.IM8.lem_diff_frame
