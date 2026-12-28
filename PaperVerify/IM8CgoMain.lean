import PaperVerify.IM8CgoSol

/-! # Function form of lem:cgo: the main theorem `cgo_fun` (see `IM8CgoFun`, `IM8CgoSol`) -/

open MeasureTheory Set FourierTransform Filter Metric Laplacian InnerProductSpace
open scoped Real ENNReal RealInnerProductSpace Topology ComplexConjugate

namespace PaperVerify.IM8

/-- `e₁`. -/
noncomputable def ee : E3 := EuclideanSpace.single 0 1

theorem ee_norm : ‖ee‖ = 1 := by simp [ee]
theorem ee_inner (x : E3) : ⟪ee, x⟫ = x 0 := by simp [ee, EuclideanSpace.inner_single_left]

/-- The frequencies `ν_m = O(κ m + s e₁)`. -/
noncomputable def nuS (O : E3 ≃ₗᵢ[ℝ] E3) (κ s : ℝ) (m : Fin 3 → ℤ) : E3 := O (κ • zv m + s • ee)

theorem nuS_add (O : E3 ≃ₗᵢ[ℝ] E3) (κ s t : ℝ) (m n : Fin 3 → ℤ) :
    nuS O κ s m + nuS O κ t n = nuS O κ (s + t) (m + n) := by
  unfold nuS; rw [← map_add, zv_add]; congr 1; module

theorem Adm.comp {K : Set E3} {p : E3 → ℂ} (hp : Adm K p) (O : E3 ≃ₗᵢ[ℝ] E3) :
    Adm (O ⁻¹' K) (p ∘ O) where
  cont := hp.cont.comp O.continuous
  supp := fun x hx => hp.supp _ hx
  four := by
    have e : 𝓕 (p ∘ O) = 𝓕 p ∘ O := by funext w; exact Real.fourier_comp_linearIsometry O p w
    rw [e]; exact (O.measurePreserving.integrable_comp_emb O.toHomeomorph.measurableEmbedding).mpr hp.four

theorem pwE_rot (O : E3 ≃ₗᵢ[ℝ] E3) (κ s : ℝ) (m : Fin 3 → ℤ) (x : E3) :
    pwE (κ • zv m + s • ee) (O.symm x) = pwE (nuS O κ s m) x := by
  have h : ⟪κ • zv m + s • ee, O.symm x⟫ = ⟪nuS O κ s m, x⟫ := by
    unfold nuS; rw [← O.inner_map_map, O.apply_symm_apply]
  unfold pwE; rw [h]

theorem in_box {a : ℝ} {y : E3} (hy : ‖y‖ < a) : y ∈ bx a := fun i =>
  (by simpa using PiLp.norm_apply_le y i : |y i| ≤ ‖y‖).trans_lt hy

/-- Expansion in the rotated box. -/
theorem box_series_rot {a : ℝ} (ha : 0 < a) {p : E3 → ℂ} (hc : Continuous p) (hb : ∃ B, ∀ x, ‖p x‖ ≤ B)
    {ρ : ℝ} (hρ : ρ < a) (hs : ∀ x, x ∉ closedBall (0 : E3) ρ → p x = 0) (O : E3 ≃ₗᵢ[ℝ] E3) (s : ℝ)
    (hsum : Summable fun m : Fin 3 → ℤ => ‖𝓕 p (nuS O (1 / (2 * a)) s m)‖) {x : E3} (hx : ‖x‖ < a) :
    p x = ∑' m : Fin 3 → ℤ, (((1 / (2 * a)) ^ 3 : ℝ) : ℂ) * 𝓕 p (nuS O (1 / (2 * a)) s m) *
      pwE (nuS O (1 / (2 * a)) s m) x := by
  haveI : Fact (0 < a) := ⟨ha⟩
  have hF : ∀ m, 𝓕 (p ∘ O) ((1 / (2 * a)) • zv m + s • ee) = 𝓕 p (nuS O (1 / (2 * a)) s m) := fun m =>
    Real.fourier_comp_linearIsometry O p _
  obtain ⟨B, hB⟩ := hb
  have hsum' : Summable fun m : Fin 3 → ℤ => ‖𝓕 (p ∘ O) ((1 / (2 * a)) • zv m + s • ee)‖ :=
    hsum.congr fun m => by rw [hF]
  have hs' : ∀ y, y ∉ bx a → (p ∘ O) y = 0 := fun y hy => hs _ fun h => hy (in_box (by
    rw [mem_closedBall_zero_iff, O.norm_map] at h; linarith))
  have hx' : O.symm x ∈ bx a := in_box (by rw [O.symm.norm_map]; exact hx)
  have h := box_series (a := a) (p := p ∘ O) (hc.comp O.continuous) ⟨B, fun x => hB _⟩ hs' (s • ee) hsum' hx'
  have e : (p ∘ O) (O.symm x) = p x := congrArg p (O.apply_symm_apply x)
  rw [← e, h]
  exact tsum_congr fun m => by rw [hF, pwE_rot]

/-- Uniform bound for the coefficients. -/
theorem coef_bound {a : ℝ} (ha : 0 < a) {K : Set E3} (hK : IsCompact K) {L : ℝ≥0∞} (hL : L ≠ ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : E3 → ℂ, Adm K q →
      ∫⁻ η, ENNReal.ofReal (wg η ^ (2 : ℝ)) * ‖𝓕 q η‖ₑ ^ (2 : ℝ) ≤ L → ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (s : ℝ),
      0 ≤ s → s ≤ 1 / (2 * a) →
      Sw (fun m => (((1 / (2 * a)) ^ 3 : ℝ) : ℂ) * 𝓕 q (nuS O (1 / (2 * a)) s m)) ≤ ENNReal.ofReal (B ^ 2) := by
  set κ := 1 / (2 * a)
  have hκ : 0 < κ := by positivity
  obtain ⟨C, hC, h⟩ := sample_weight hK hκ (s := 2) (by norm_num)
  set A := (1 + κ⁻¹ ^ 2) * (2 * (1 + κ ^ 2))
  have hA : 0 < A := by positivity
  set X := ENNReal.ofReal ((A * κ ^ 3) ^ (2 : ℝ)) * (C * L)
  have hX : X ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hC hL)
  refine ⟨Real.sqrt X.toReal, Real.sqrt_nonneg _, fun q hq hqL O s hs0 hs1 => ?_⟩
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hX]
  have h1 := (h q hq O (s • ee)).trans (mul_le_mul' le_rfl hqL)
  refine le_trans ?_ (mul_le_mul' le_rfl h1)
  unfold Sw
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  have hν : O (κ • zv m + s • ee) = nuS O κ s m := rfl
  rw [hν]
  have hj : jap2 m ≤ A * wg (nuS O κ s m) := by
    unfold nuS; rw [wg_iso]
    refine jap_le hκ hκ.le m ?_
    rw [norm_smul, ee_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1
  have hw := wg_pos (nuS O κ s m)
  have e1 : ‖((κ ^ 3 : ℝ) : ℂ) * 𝓕 q (nuS O κ s m)‖ₑ = ENNReal.ofReal (κ ^ 3) * ‖𝓕 q (nuS O κ s m)‖ₑ := by
    rw [enorm_mul, ← ofReal_norm ((κ ^ 3 : ℝ) : ℂ), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [e1]
  have hjw : ENNReal.ofReal (jap2 m) ≤ ENNReal.ofReal A * ENNReal.ofReal (wg (nuS O κ s m)) := by
    rw [← ENNReal.ofReal_mul hA.le]; exact ENNReal.ofReal_le_ofReal hj
  calc _ ≤ (ENNReal.ofReal A * ENNReal.ofReal (wg (nuS O κ s m)) *
        (ENNReal.ofReal (κ ^ 3) * ‖𝓕 q (nuS O κ s m)‖ₑ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (mul_le_mul' hjw le_rfl) (by norm_num)
    _ = (ENNReal.ofReal (A * κ ^ 3) * (ENNReal.ofReal (wg (nuS O κ s m)) * ‖𝓕 q (nuS O κ s m)‖ₑ)) ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_mul hA.le]; congr 1; ring
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hw.le (by norm_num)]

/-- Lower bound for the symbol. -/
theorem sym_low {O : E3 ≃ₗᵢ[ℝ] E3} {κ T ε : ℝ} (hκ : 0 < κ) (hT : 0 < T) (hε : |ε| = 1) {X Y : E3}
    (hY : Y = (ε * T) • O ee) (m : Fin 3 → ℤ) :
    2 * π * κ * T ≤ ‖sym X Y (nuS O κ (κ / 2) m)‖ := by
  have h1 : ⟪Y, nuS O κ (κ / 2) m⟫ = ε * T * (κ * ((m 0 : ℝ) + 1 / 2)) := by
    have h0 : (κ • zv m + (κ / 2) • ee : E3) 0 = κ * ((m 0 : ℝ) + 1 / 2) := by
      simp [zv, ee]; ring
    rw [hY, real_inner_smul_left, nuS, O.inner_map_map, ee_inner, h0]
  have h2 : (sym X Y (nuS O κ (κ / 2) m)).im = 4 * π * ⟪Y, nuS O κ (κ / 2) m⟫ := by
    unfold sym
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [h2, h1]
  have h3 : (1 / 2 : ℝ) ≤ |(m 0 : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 (m 0) with h | h
    · have : (0 : ℝ) ≤ m 0 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (m 0 : ℝ) ≤ -1 := by exact_mod_cast (by omega : m 0 ≤ -1)
      rw [abs_of_nonpos (by linarith)]; linarith
  have hp : 0 < 4 * π * T * κ := by positivity
  rw [show 4 * π * (ε * T * (κ * ((m 0 : ℝ) + 1 / 2))) = ε * ((4 * π * T * κ) * ((m 0 : ℝ) + 1 / 2)) by ring,
    abs_mul, abs_mul, hε, abs_of_pos hp]
  nlinarith

/-- `|ν||c| ≤ (Z+1)|c| + |σc|`. -/
theorem nu_c {X Y ν : E3} {z : ℂ} : ‖ν‖ * ‖z‖ ≤ (‖X‖ + ‖Y‖ + 1) * ‖z‖ + ‖sym X Y ν * z‖ := by
  set Z := ‖X‖ + ‖Y‖
  have hZ : 0 ≤ Z := by positivity
  rcases le_or_gt ‖ν‖ (Z + 1) with h | h
  · have := mul_le_mul_of_nonneg_right h (norm_nonneg z)
    linarith [norm_nonneg (sym X Y ν * z)]
  · have h1 : ‖ν‖ ≤ ‖sym X Y ν‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      have h2 : (sym X Y ν).re = 4 * π ^ 2 * ‖ν‖ ^ 2 + 4 * π * ⟪X, ν⟫ := by
        unfold sym
        rw [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
      rw [h2]
      refine le_trans ?_ (le_abs_self _)
      have h3 := (abs_le.mp (abs_real_inner_le_norm X ν)).1
      have hpi := Real.pi_gt_three
      have hX : ‖X‖ ≤ Z := by simp only [Z]; linarith [norm_nonneg Y]
      have h4 : ‖X‖ * ‖ν‖ ≤ (‖ν‖ - 1) * ‖ν‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have hν : 1 ≤ ‖ν‖ := by linarith
      have h5 : 4 * π * ⟪X, ν⟫ ≥ -(4 * π * ((‖ν‖ - 1) * ‖ν‖)) := by
        have : -((‖ν‖ - 1) * ‖ν‖) ≤ ⟪X, ν⟫ := by linarith
        nlinarith [Real.pi_pos]
      have h6 : 4 * π * ‖ν‖ ^ 2 ≤ 4 * π ^ 2 * ‖ν‖ ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg ‖ν‖)) (by linarith : 0 ≤ π - 1)]
      nlinarith
    rw [norm_mul]
    have := mul_le_mul_of_nonneg_right h1 (norm_nonneg z)
    nlinarith [norm_nonneg z]

/-- **lem:cgo (function form)**. -/
theorem cgo_fun {a ρ k : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < a) {K : Set E3} (hK : IsCompact K)
    (hKρ : K ⊆ closedBall 0 ρ) {L : ℝ≥0∞} (hL : L ≠ ⊤) :
    ∃ T0 C : ℝ, 1 ≤ T0 ∧ 0 ≤ C ∧ ∀ q : E3 → ℂ, Adm K q →
      ∫⁻ η, ENNReal.ofReal (wg η ^ (2 : ℝ)) * ‖𝓕 q η‖ₑ ^ (2 : ℝ) ≤ L →
      ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (X Y : E3) (T ε : ℝ), T0 ≤ T → |ε| = 1 → Y = (ε * T) • O ee → ⟪X, Y⟫ = 0 →
      ‖X‖ ^ 2 - ‖Y‖ ^ 2 = k ^ 2 →
      ∃ c : (Fin 3 → ℤ) → ℂ, Sw c ≤ ENNReal.ofReal ((C / T) ^ 2) ∧
        ∀ e > 0, ∃ F0 : Finset (Fin 3 → ℤ), ∀ F, F0 ⊆ F → ∀ x ∈ closedBall (0 : E3) ρ,
          ‖Δ (uF X Y (nuS O (1 / (2 * a)) (1 / (2 * a) / 2)) c F) x + (k : ℂ) ^ 2 *
              uF X Y (nuS O (1 / (2 * a)) (1 / (2 * a) / 2)) c F x +
            q x * uF X Y (nuS O (1 / (2 * a)) (1 / (2 * a) / 2)) c F x‖ ≤ e ∧
          ‖uF X Y (nuS O (1 / (2 * a)) (1 / (2 * a) / 2)) c F x‖ ≤
            C * (1 + ‖X‖ + ‖Y‖) * Real.exp (ρ * ‖Y‖) ∧
          ∀ v, ‖fderiv ℝ (uF X Y (nuS O (1 / (2 * a)) (1 / (2 * a) / 2)) c F) x v‖ ≤
            C * (1 + ‖X‖ + ‖Y‖) * Real.exp (ρ * ‖Y‖) * ‖v‖ := by
  have ha : 0 < a := hρ0.trans hρ
  set κ := 1 / (2 * a)
  have hκ : 0 < κ := by positivity
  obtain ⟨B, hB, hcoef⟩ := coef_bound ha hK hL
  set Kc := (J2 + 1) * B
  have hKc : 0 ≤ Kc := mul_nonneg (by linarith [J2_nn]) hB
  have hpi := Real.pi_pos
  set T0 := max 1 (2 * Kc / (2 * π * κ))
  set C1 := 2 * Kc / (2 * π * κ)
  have hC1 : 0 ≤ C1 := by positivity
  set S1 := J1 * C1
  set S2 := J1 * (2 * Kc)
  have hS1 : 0 ≤ S1 := mul_nonneg J1_nn hC1
  have hS2 : 0 ≤ S2 := mul_nonneg J1_nn (by positivity)
  set C := C1 + (1 + S1) + 2 * π * (S1 + S2)
  have hC : 0 ≤ C := by positivity
  refine ⟨T0, C, le_max_left _ _, hC, fun q hq hqL O X Y T ε hT hε hY hXY hk => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTp : 0 < T := by linarith
  set ν := nuS O κ (κ / 2)
  set g : (Fin 3 → ℤ) → ℂ := fun m => ((κ ^ 3 : ℝ) : ℂ) * 𝓕 q (ν m)
  set qs : (Fin 3 → ℤ) → ℂ := fun m => ((κ ^ 3 : ℝ) : ℂ) * 𝓕 q (nuS O κ 0 m)
  have hgS : Sw g ≤ ENNReal.ofReal (B ^ 2) := hcoef q hq hqL O (κ / 2) (by positivity) (by show κ / 2 ≤ κ; linarith)
  have hqS : Sw qs ≤ ENNReal.ofReal (B ^ 2) := hcoef q hq hqL O 0 le_rfl hκ.le
  have hT' : 0 < 2 * π * κ * T := by positivity
  have hsmall : (J2 + 1) * B / (2 * π * κ * T) ≤ 1 / 2 := by
    show Kc / (2 * π * κ * T) ≤ 1 / 2
    rw [div_le_iff₀ hT']
    have h1 : 2 * Kc / (2 * π * κ) ≤ T := (le_max_right _ _).trans hT
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨c, heq, hcS, hhS⟩ := cgo_coeff hB hT' hgS hqS (sym_low (X := X) hκ hTp hε hY) hsmall
  set h : (Fin 3 → ℤ) → ℂ := fun m => sym X Y (ν m) * c m
  have hcT : 2 * ((J2 + 1) * B) / (2 * π * κ * T) = C1 / T := by
    show 2 * Kc / (2 * π * κ * T) = 2 * Kc / (2 * π * κ) / T
    rw [div_div]
  rw [hcT] at hcS
  obtain ⟨hcs, hcn⟩ := l1_of (div_nonneg hC1 hTp.le) hcS
  obtain ⟨hhs, hhn⟩ := l1_of (by positivity) hhS
  obtain ⟨hgs, -⟩ := l1_of hB hgS
  obtain ⟨hqs, -⟩ := l1_of hB hqS
  have hcn1 : ∑' m, ‖c m‖ ≤ S1 := hcn.trans (mul_le_mul_of_nonneg_left (div_le_self hC1 hT1) J1_nn)
  have hCC : C1 ≤ C := by simp only [C]; nlinarith
  refine ⟨c, hcS.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (div_nonneg hC1 hTp.le)
    (div_le_div_of_nonneg_right hCC hTp.le) 2)), fun e he => ?_⟩
  -- `q` is bounded
  have hqb : ∃ Bq, ∀ x, ‖q x‖ ≤ Bq := by
    obtain ⟨Bq, hBq⟩ := hK.exists_bound_of_continuousOn hq.cont.continuousOn
    exact ⟨max Bq 0, fun x => by
      by_cases hx : x ∈ K
      · exact (hBq x hx).trans (le_max_left _ _)
      · rw [hq.supp x hx, norm_zero]; exact le_max_right _ _⟩
  obtain ⟨Bq, hBq⟩ := hqb
  have hBq0 : 0 ≤ Bq := (norm_nonneg _).trans (hBq 0)
  have hκ3 : ((κ ^ 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (κ ^ 3 : ℝ) ≠ 0)
  have hκ3n : 0 < ‖((κ ^ 3 : ℝ) : ℂ)‖ := norm_pos_iff.mpr hκ3
  have sum4 : ∀ s, (Summable fun m => ‖((κ ^ 3 : ℝ) : ℂ) * 𝓕 q (nuS O κ s m)‖) →
      Summable fun m => ‖𝓕 q (nuS O κ s m)‖ := fun s hs => by
    simp only [norm_mul] at hs
    exact (summable_mul_left_iff hκ3n.ne').mp hs
  have hqsupp : ∀ x, x ∉ closedBall (0 : E3) ρ → q x = 0 := fun x hx => hq.supp x fun hh => hx (hKρ hh)
  -- the equation in the box
  have hbox : ∀ x : E3, ‖x‖ < a → q x * (1 + ∑' m, c m * pwE (ν m) x) = ∑' m, h m * pwE (ν m) x := by
    intro x hx
    have b1 := box_series_rot ha hq.cont ⟨Bq, hBq⟩ hρ hqsupp O (κ / 2) (sum4 _ hgs) hx
    have b2 := box_series_rot ha hq.cont ⟨Bq, hBq⟩ hρ hqsupp O 0 (sum4 _ hqs) hx
    have p1 := prod_series hqs hcs (e := fun m => pwE (nuS O κ 0 m) x) (f := fun m => pwE (ν m) x)
      (g := fun m => pwE (ν m) x) (fun m => pwE_norm _ _) (fun m => pwE_norm _ _) (fun k' n => by
        simp only [ν]; rw [← pwE_add, nuS_add, zero_add])
    have s1 : Summable fun m => g m * pwE (ν m) x :=
      Summable.of_norm (by simpa [norm_mul, pwE_norm] using hgs)
    have s3 : Summable fun m => h m * pwE (ν m) x :=
      Summable.of_norm (by simpa [norm_mul, pwE_norm] using hhs)
    have e4 : ∀ m, (∑' k, qs k * c (m - k)) * pwE (ν m) x = h m * pwE (ν m) x - g m * pwE (ν m) x := fun m => by
      have := heq m
      show _ = sym X Y (ν m) * c m * pwE (ν m) x - g m * pwE (ν m) x
      rw [this]; ring
    have b1' : q x = ∑' m, g m * pwE (ν m) x := b1
    have b2' : q x = ∑' m, qs m * pwE (nuS O κ 0 m) x := b2
    rw [mul_add, mul_one]
    conv_lhs => rw [b1']; rhs; rw [← b1', b2']
    rw [p1]
    simp only [e4]
    rw [s3.tsum_sub s1]; ring
  -- the remaining sum
  set Ex := Real.exp (ρ * ‖Y‖)
  have hEx : 0 < Ex := Real.exp_pos _
  have hExl : ∀ x ∈ closedBall (0 : E3) ρ, ∀ ν', ‖eC (mu3 X Y ν') x‖ ≤ Ex := fun x hx ν' => by
    refine (eC_norm X Y ν' x).trans (Real.exp_le_exp.mpr ?_)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
  set e' := e / (Ex * (Bq + 1) * 2)
  have he' : 0 < e' := by positivity
  have t1 := (tendsto_tsum_compl_atTop_zero fun m => ‖c m‖).eventually (gt_mem_nhds he')
  have t2 := (tendsto_tsum_compl_atTop_zero fun m => ‖h m‖).eventually (gt_mem_nhds he')
  obtain ⟨F0, hF0⟩ := eventually_atTop.mp (t1.and t2)
  refine ⟨F0, fun F hF x hx => ?_⟩
  obtain ⟨r1, r2⟩ := hF0 F hF
  have hxa : ‖x‖ < a := (mem_closedBall_zero_iff.mp hx).trans_lt hρ
  have rem : ∀ {d : (Fin 3 → ℤ) → ℂ}, (Summable fun m => ‖d m‖) →
      ‖∑' m, d m * pwE (ν m) x - ∑ m ∈ F, d m * pwE (ν m) x‖ ≤ ∑' m : {m // m ∉ F}, ‖d m‖ := by
    intro d hd
    have hds : Summable fun m => d m * pwE (ν m) x :=
      Summable.of_norm (by simpa [norm_mul, pwE_norm] using hd)
    rw [← hds.sum_add_tsum_subtype_compl F, add_sub_cancel_left]
    have hds' : Summable fun m : {m // m ∉ F} => ‖d m‖ := hd.subtype _
    exact tsum_of_norm_bounded hds'.hasSum fun m => by rw [norm_mul, pwE_norm, mul_one]
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [uF_lap hXY hk, uF_eq]
    set P := ∑ m ∈ F, c m * pwE (ν m) x
    set P' := ∑' m, c m * pwE (ν m) x
    set H := ∑ m ∈ F, sym X Y (ν m) * c m * pwE (ν m) x
    set H' := ∑' m, h m * pwE (ν m) x
    have e5 : -(eC (mu3 X Y 0) x * H) + q x * (eC (mu3 X Y 0) x * (1 + P)) =
        eC (mu3 X Y 0) x * ((H' - H) - q x * (P' - P)) := by
      have := hbox x hxa
      linear_combination (eC (mu3 X Y 0) x) * this
    rw [e5, norm_mul]
    have n1 : ‖H' - H‖ ≤ e' := (rem hhs).trans r2.le
    have n2 : ‖P' - P‖ ≤ e' := (rem hcs).trans r1.le
    have n3 : ‖(H' - H) - q x * (P' - P)‖ ≤ e' + Bq * e' := by
      refine (norm_sub_le _ _).trans (add_le_add n1 ?_)
      rw [norm_mul]; exact mul_le_mul (hBq x) n2 (norm_nonneg _) hBq0
    calc _ ≤ Ex * (e' + Bq * e') := mul_le_mul (hExl x hx 0) n3 (norm_nonneg _) hEx.le
      _ = e / 2 := by simp only [e']; field_simp; ring
      _ ≤ e := by linarith
  · have hle : ‖uF X Y ν c F x‖ ≤ Ex * (1 + S1) := by
      rw [uF_eq, norm_mul]
      refine mul_le_mul (hExl x hx 0) ?_ (norm_nonneg _) hEx.le
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
      simp only [norm_mul, pwE_norm, mul_one]
      exact (hcs.sum_le_tsum F fun _ _ => norm_nonneg _).trans hcn1
    refine hle.trans ?_
    have h5 : 1 + S1 ≤ C * (1 + ‖X‖ + ‖Y‖) := by
      have : 1 + S1 ≤ C := by simp only [C]; nlinarith
      nlinarith [norm_nonneg X, norm_nonneg Y]
    calc Ex * (1 + S1) ≤ Ex * (C * (1 + ‖X‖ + ‖Y‖)) := mul_le_mul_of_nonneg_left h5 hEx.le
      _ = _ := by ring
  · rw [uF_fderiv]
    set Z := ‖X‖ + ‖Y‖
    have hZ : 0 ≤ Z := by positivity
    have m0 : ‖eC (mu3 X Y 0) x * linC (mu3 X Y 0) v‖ ≤ Ex * (Z * ‖v‖) := by
      rw [norm_mul]
      refine mul_le_mul (hExl x hx 0) ((linC_norm X Y 0 v).trans ?_) (norm_nonneg _) hEx.le
      rw [norm_zero, mul_zero, add_zero]
    have m1 : ∀ m, ‖c m * (eC (mu3 X Y (ν m)) x * linC (mu3 X Y (ν m)) v)‖ ≤
        Ex * ‖v‖ * ((Z + 2 * π * (Z + 1)) * ‖c m‖ + 2 * π * ‖h m‖) := by
      intro m
      rw [norm_mul, norm_mul]
      have n1 := hExl x hx (ν m)
      have n2 := linC_norm X Y (ν m) v
      have n3 := nu_c (X := X) (Y := Y) (ν := ν m) (z := c m)
      have n4 : ‖eC (mu3 X Y (ν m)) x‖ * ‖linC (mu3 X Y (ν m)) v‖ ≤ Ex * ((Z + 2 * π * ‖ν m‖) * ‖v‖) :=
        mul_le_mul n1 n2 (norm_nonneg _) hEx.le
      calc _ ≤ ‖c m‖ * (Ex * ((Z + 2 * π * ‖ν m‖) * ‖v‖)) := mul_le_mul_of_nonneg_left n4 (norm_nonneg _)
        _ = Ex * ‖v‖ * (Z * ‖c m‖ + 2 * π * (‖ν m‖ * ‖c m‖)) := by ring
        _ ≤ Ex * ‖v‖ * (Z * ‖c m‖ + 2 * π * ((Z + 1) * ‖c m‖ + ‖h m‖)) := by gcongr
        _ = _ := by ring
    have m2 : ‖∑ m ∈ F, c m * (eC (mu3 X Y (ν m)) x * linC (mu3 X Y (ν m)) v)‖ ≤
        Ex * ‖v‖ * ((Z + 2 * π * (Z + 1)) * S1 + 2 * π * S2) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => m1 m).trans ?_)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have q1 := (hcs.sum_le_tsum F fun _ _ => norm_nonneg _).trans hcn1
      have q2 := (hhs.sum_le_tsum F fun _ _ => norm_nonneg _).trans hhn
      gcongr
    refine (norm_add_le _ _).trans ((add_le_add m0 m2).trans ?_)
    have h6 : Z + ((Z + 2 * π * (Z + 1)) * S1 + 2 * π * S2) ≤ C * (1 + Z) := by
      simp only [C]
      nlinarith [mul_nonneg hC1 hZ, mul_nonneg hS1 hZ, mul_nonneg (mul_nonneg hpi.le hS2) hZ,
        mul_nonneg hpi.le hS2]
    calc _ = (Z + ((Z + 2 * π * (Z + 1)) * S1 + 2 * π * S2)) * (Ex * ‖v‖) := by ring
      _ ≤ C * (1 + Z) * (Ex * ‖v‖) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by simp only [Z]; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.cgo_fun
