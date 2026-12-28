import PaperVerify.IM8DcTail2
import PaperVerify.IM8StB2

/-!
# Kernel estimates for (eq:incident) and (eq:physical-end)

* `ker_tail`: if on every sphere `|z| = r < R` the kernel `κ(z)` differs from a polynomial of degree `n` by `≤ ε`
  and has spherical harmonic coefficients `c_a j_l(kr)`, and `ψ ⟂ h_a` (`l_a ≤ n`), then
  `|∫κψ| ≤ √(4πR³) ε‖ψ‖`;
* `tail_re`: `Re Φ(w-z)`, `d₀ ≤ |w| ≤ B`, `R ≤ d₀/100`; `tail_im`: `Im Φ(w-z) = (k/4π) sinc(k|w-z|)`, `|w| ≤ B`;
both are `≤ C 4^{-n}‖ψ‖`.
-/

open MeasureTheory Metric Set Filter Topology
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

/-- The continuous form of `Im Φ`. -/
noncomputable def ks (k : ℝ) (z w : E3) : ℝ := k / (4 * Real.pi) * Real.sinc (k * dist z w)

theorem ks_cont (k : ℝ) (z : E3) : Continuous fun w => ks k z w := continuous_const.mul (Real.continuous_sinc.comp (by fun_prop))

theorem ks_bd {k : ℝ} (hk : 0 ≤ k) (z w : E3) : |ks k z w| ≤ k / (4 * Real.pi) := by
  have := Real.pi_pos
  rw [ks, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sinc_le_one _)

theorem PhiK_split {k : ℝ} (hk : 0 < k) {z w : E3} (h : z ≠ w) : PhiK k (z, w) = (kk k z w : ℂ) + Complex.I * (ks k z w : ℂ) := by
  have hd : 0 < dist z w := dist_pos.mpr h
  have hpi := Real.pi_pos
  have e1 : PhiK k (z, w) = Complex.exp (((k * dist z w : ℝ) : ℂ) * Complex.I) / ((4 * Real.pi * dist z w : ℝ) : ℂ) := by simp only [PhiK, dist_eq_norm]
  rw [e1]
  apply Complex.ext
  · rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
      one_mul, sub_zero, sub_self, add_zero]
    rfl
  · rw [Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
    have hk' : k ≠ 0 := hk.ne'
    have hd' : dist z w ≠ 0 := hd.ne'
    rw [ks, Real.sinc_of_ne_zero (by positivity)]
    field_simp

theorem hasSum_sinc (x : ℝ) : HasSum (fun m : ℕ => (-1) ^ m * (x ^ 2) ^ m / ((2 * m + 1).factorial : ℝ)) (Real.sinc x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Real.sinc_zero]
    have := hasSum_single (f := fun m : ℕ => (-1 : ℝ) ^ m * ((0 : ℝ) ^ 2) ^ m / ((2 * m + 1).factorial : ℝ)) 0 (fun m hm => by simp [hm])
    simpa using this
  · rw [Real.sinc_of_ne_zero hx]
    refine ((Real.hasSum_sin x).div_const x).congr_fun ?_
    intro m
    have e : x ^ (2 * m + 1) = (x ^ 2) ^ m * x := by rw [pow_succ, pow_mul]
    rw [e]; field_simp

theorem sinc_poly {X : ℝ} (hX : 0 ≤ X) (K : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ X) :
    |Real.sinc (Real.sqrt s) - ∑ m ∈ Finset.range K, (-1) ^ m * s ^ m / ((2 * m + 1).factorial : ℝ)| ≤ Real.exp (4 * X) * (1 / 4) ^ K := by
  have h1 := hasSum_sinc (Real.sqrt s)
  simp_rw [Real.sq_sqrt hs0] at h1
  have h2 := (hasSum_nat_add_iff' K).mpr h1
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun m => (4 * X) ^ m / (m.factorial : ℝ) := ⟨_, rfl⟩
  have hgs : HasSum g (Real.exp (4 * X)) := by
    rw [hg, Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (4 * X)
  have hg0 : ∀ m, 0 ≤ g m := fun m => by rw [hg]; positivity
  have h3 : ∀ m, ‖(-1 : ℝ) ^ (m + K) * s ^ (m + K) / ((2 * (m + K) + 1).factorial : ℝ)‖ ≤ (1 / 4) ^ K * g (m + K) := by
    intro m
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hg]
    have a1 : (((m + K).factorial : ℕ) : ℝ) ≤ ((2 * (m + K) + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
    have a2 : 0 < ((m + K).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have a3 : s ^ (m + K) ≤ (1 / 4) ^ K * (4 * X) ^ (m + K) := by
      calc s ^ (m + K) ≤ X ^ (m + K) := by gcongr
        _ = (1 / 4) ^ K * (4 ^ K * X ^ (m + K)) := by rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (1 / 4) ^ K * (4 ^ (m + K) * X ^ (m + K)) := by gcongr <;> first | norm_num | omega
        _ = _ := by rw [mul_pow]
    calc s ^ (m + K) / ((2 * (m + K) + 1).factorial : ℝ) ≤ ((1 / 4) ^ K * (4 * X) ^ (m + K)) / ((m + K).factorial : ℝ) := div_le_div₀ (by positivity) a3 a2 a1
      _ = _ := by ring
  have h4 : Summable fun m => (1 / 4 : ℝ) ^ K * g (m + K) := ((summable_nat_add_iff K).mpr hgs.summable).mul_left _
  have h5 := tsum_of_norm_bounded h4.hasSum h3
  rw [h2.tsum_eq, Real.norm_eq_abs] at h5
  refine h5.trans ?_
  rw [tsum_mul_left, mul_comm]
  gcongr
  have h6 := hgs.summable.sum_add_tsum_nat_add K
  rw [hgs.tsum_eq] at h6
  have : 0 ≤ ∑ i ∈ Finset.range K, g i := Finset.sum_nonneg fun i _ => hg0 i
  linarith

/-- Polynomial approximation of `Im Φ` on spheres. -/
theorem ks_poly {k B : ℝ} (hk : 0 ≤ k) (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : E3, ‖w‖ ≤ B → ∀ r : ℝ, 0 ≤ r → r ≤ B → ∀ n : ℕ,
    ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ n ∧ ∀ η : S2, |ks k w (r • (η : E3)) - polyFun P η| ≤ C * (1 / 4) ^ (n + 1) := by
  have hpi := Real.pi_pos
  refine ⟨k / (4 * Real.pi) * Real.exp (4 * (k ^ 2 * (2 * B) ^ 2)), by positivity, fun w hw r hr0 hr n => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L : MvPolynomial (Fin 3) ℝ, L = MvPolynomial.C (k ^ 2 * (‖w‖ ^ 2 + r ^ 2)) - ∑ i, MvPolynomial.C (k ^ 2 * (2 * r * w i)) * MvPolynomial.X i := ⟨_, rfl⟩
  have hLd : L.totalDegree ≤ 1 := by
    rw [hL]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by rw [MvPolynomial.totalDegree_C]; norm_num) ?_)
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun m => (-1) ^ m / ((2 * m + 1).factorial : ℝ) := ⟨_, rfl⟩
  refine ⟨MvPolynomial.C (k / (4 * Real.pi)) * ∑ m ∈ Finset.range (n + 1), MvPolynomial.C (c m) * L ^ m, ?_, fun η => ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have := Finset.mem_range.mp hm
    calc m * L.totalDegree ≤ m * 1 := Nat.mul_le_mul_left _ hLd
      _ ≤ n := by omega
  · obtain ⟨x, hx⟩ : ∃ x, x = k ^ 2 * dist w (r • (η : E3)) ^ 2 := ⟨_, rfl⟩
    have hη : ‖(η : E3)‖ = 1 := norm_S2 η
    have hLe : MvPolynomial.eval (fun i => (η : E3) i) L = x := by
      rw [hL, hx, map_sub, map_sum]
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [dist_eq_norm, norm_sub_sq_real, norm_smul, hη, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right, PiLp.inner_apply]
      have : ∑ i, k ^ 2 * (2 * r * w i) * (η : E3) i = k ^ 2 * (2 * (r * ∑ i, inner ℝ (w i) ((η : E3) i))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring
      rw [this]; ring
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hxu : x ≤ k ^ 2 * (2 * B) ^ 2 := by
      rw [hx]
      have : dist w (r • (η : E3)) ≤ 2 * B := by
        rw [dist_eq_norm]; refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, hη, mul_one, Real.norm_of_nonneg hr0]; linarith
      gcongr
    have hsq : Real.sqrt x = k * dist w (r • (η : E3)) := by rw [hx, ← mul_pow, Real.sqrt_sq (by positivity)]
    have h3 := sinc_poly (by positivity : 0 ≤ k ^ 2 * (2 * B) ^ 2) (n + 1) hx0 hxu
    rw [hsq] at h3
    have h4 : polyFun (MvPolynomial.C (k / (4 * Real.pi)) * ∑ m ∈ Finset.range (n + 1), MvPolynomial.C (c m) * L ^ m) η =
        k / (4 * Real.pi) * ∑ m ∈ Finset.range (n + 1), (-1) ^ m * x ^ m / ((2 * m + 1).factorial : ℝ) := by
      rw [polyFun, map_mul, map_sum, MvPolynomial.eval_C]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_pow, MvPolynomial.eval_C, hLe, hc]; ring
    rw [h4, ks, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ k / (4 * Real.pi)), mul_assoc]
    gcongr

/-- Spherical harmonic coefficients of `Im Φ`. -/
theorem ks_swap {k : ℝ} (hk : 0 < k) (l : ℕ) {p : E3 → ℝ} (hp : SH l p) (w : E3) {r : ℝ} (hr : 0 < r) :
    ∫ η : S2, ks k w (r • (η : E3)) * res p η ∂sigma2 = k * wav k l p w * sbj l (k * r) := by
  -- the case `‖w‖ < ρ`
  have big : ∀ (w : E3) (ρ : ℝ), ‖w‖ < ρ → ∫ η : S2, ks k w (ρ • (η : E3)) * res p η ∂sigma2 = k * wav k l p w * sbj l (k * ρ) := by
    intro w ρ hw
    have h1 := add_formula hk l hp hw
    have hρ : 0 < ρ := (norm_nonneg w).trans_lt hw
    have hne : ∀ η : S2, ρ • (η : E3) ≠ w := by
      intro η h
      have h2 : ‖ρ • (η : E3)‖ = ‖w‖ := by rw [h]
      rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hρ] at h2
      linarith
    have hc : Continuous fun η : S2 => Phi k (ρ • (η : E3) - w) * (res p η : ℂ) := by
      refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (res_cont hp))
      rw [continuous_iff_continuousAt]
      intro η
      exact ((Phi_contDiffAt k (sub_ne_zero.mpr (hne η))).continuousAt).comp (f := fun η : S2 => ρ • (η : E3) - w) (by fun_prop)
    have hi := integrable_S2c hc
    have h2 : ∀ η : S2, ks k w (ρ • (η : E3)) * res p η = (Phi k (ρ • (η : E3) - w) * (res p η : ℂ)).im := by
      intro η
      rw [← PhiK_eq_Phi, PhiK_split hk (hne η), Complex.im_mul_ofReal]
      have : ks k (ρ • (η : E3)) w = ks k w (ρ • (η : E3)) := by rw [ks, ks, dist_comm]
      rw [← this]; simp
    simp_rw [h2]
    have h3 := (Complex.imCLM.integral_comp_comm hi)
    simp only [Complex.imCLM_apply] at h3
    rw [h3, h1]
    simp only [hl]
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]; ring
  -- `r < ‖w‖`
  have small : ∀ r : ℝ, 0 < r → r < ‖w‖ → ∫ η : S2, ks k w (r • (η : E3)) * res p η ∂sigma2 = k * wav k l p w * sbj l (k * r) := by
    intro r hr hw
    have hw0 : 0 < ‖w‖ := hr.trans hw
    obtain ⟨ω, hω⟩ : ∃ ω : S2, (ω : E3) = ‖w‖⁻¹ • w := ⟨⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']⟩, rfl⟩
    have hwω : w = ‖w‖ • (ω : E3) := by erw [hω, smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]
    have h1 := big (r • (ω : E3)) ‖w‖ (by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr]; exact hw)
    have h2 : ∀ η : S2, ks k (r • (ω : E3)) (‖w‖ • (η : E3)) = ks k w (r • (η : E3)) := by
      intro η
      rw [ks, ks]; congr 3
      rw [dist_eq_norm, dist_eq_norm]
      conv_rhs => rw [hwω]
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sub_sq_real, norm_sub_sq_real]
      simp only [norm_smul, norm_S2, real_inner_smul_left, real_inner_smul_right, real_inner_comm (ω : E3) (η : E3)]
      ring
    simp_rw [h2] at h1
    rw [h1, wav_polar k l p hr ω, res, hω, wav]; ring
  rcases lt_trichotomy r ‖w‖ with h | h | h
  · exact small r hr h
  · -- continuity
    have hF : Continuous fun ρ : ℝ => ∫ η : S2, ks k w (ρ • (η : E3)) * res p η ∂sigma2 := by
      have h1 : Continuous (Function.uncurry fun (ρ : ℝ) (η : S2) => ks k w (ρ • (η : E3)) * res p η) := by
        refine Continuous.mul ?_ ((res_cont hp).comp continuous_snd)
        exact (ks_cont k w).comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
      have h2 := continuous_parametric_integral_of_continuous (μ := sigma2) h1 (s := Set.univ) isCompact_univ
      simpa using h2
    have hG : Continuous fun ρ : ℝ => k * wav k l p w * sbj l (k * ρ) := continuous_const.mul ((sbj_continuous l).comp (continuous_const.mul continuous_id))
    have h1 : Tendsto (fun ρ : ℝ => ∫ η : S2, ks k w (ρ • (η : E3)) * res p η ∂sigma2) (𝓝[>] r) (𝓝 (∫ η : S2, ks k w (r • (η : E3)) * res p η ∂sigma2)) :=
      hF.continuousAt.continuousWithinAt
    have h2 : Tendsto (fun ρ : ℝ => ∫ η : S2, ks k w (ρ • (η : E3)) * res p η ∂sigma2) (𝓝[>] r) (𝓝 (k * wav k l p w * sbj l (k * r))) := by
      refine Tendsto.congr' ?_ (hG.continuousAt.continuousWithinAt (s := Ioi r))
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact (big w ρ (by rw [← h]; exact hρ)).symm
    exact tendsto_nhds_unique h1 h2
  · exact big w r h

namespace FM

/-- **Tail of the kernel**. -/
theorem ker_tail (F : FM) {n : ℕ} {κ : E3 → ℝ} (hκm : Measurable κ) (hκb : ∃ C : ℝ, ∀ z ∈ ball (0 : E3) F.R, |κ z| ≤ C)
    (hκc : ∀ r : ℝ, 0 < r → r < F.R → Continuous fun η : S2 => κ (r • (η : E3))) {c : WI n → ℝ}
    (hco : ∀ (a : WI n) (r : ℝ), 0 < r → r < F.R → ∫ η : S2, κ (r • (η : E3)) * res (ph a.1 a.2) η ∂sigma2 = c a * sbj a.1 (F.k * r)) {ε : ℝ} (hε : 0 ≤ ε)
    (hpo : ∀ r : ℝ, 0 < r → r < F.R → ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ n ∧ ∀ η : S2, |κ (r • (η : E3)) - polyFun P η| ≤ ε)
    {ψ : XR F.R} (h0 : ∀ a : WI n, pair (muR F.R) (F.h n a) ψ = 0) :
    ‖∫ z, (κ z : ℂ) * (ψ : E3 → ℂ) z ∂(muR F.R)‖ ≤ Real.sqrt (F.R ^ 3 * (4 * Real.pi)) * ε * ‖ψ‖ := by
  have hR := F.hR
  have hpi := Real.pi_pos
  obtain ⟨e, he⟩ : ∃ e : E3 → ℝ, ∀ z, e z = κ z - ∑ a, c a * wav F.k a.1 (ph a.1 a.2) z := ⟨_, fun _ => rfl⟩
  have hem : Measurable e := by
    have : e = fun z => κ z - ∑ a, c a * wav F.k a.1 (ph a.1 a.2) z := funext he
    rw [this]
    exact hκm.sub (Finset.measurable_sum _ fun a _ => (wav_meas F.k a.1 (ph_cont _ _)).const_mul _)
  have heb : ∃ C : ℝ, ∀ z ∈ ball (0 : E3) F.R, |e z| ≤ C := by
    choose B hB0 hB using fun a : WI n => wav_bd F.k a.1 (ph_cont a.1 a.2) F.R
    obtain ⟨C, hC⟩ := hκb
    refine ⟨C + ∑ a, |c a| * B a, fun z hz => ?_⟩
    rw [he]
    refine (abs_sub _ _).trans (add_le_add (hC z hz) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)))
    rw [abs_mul]; have := hB a z hz; gcongr
  obtain ⟨E, hE, hEn⟩ := ball_L2 (R := F.R) (A := 4 * Real.pi * ε ^ 2) hR le_rfl (by positivity) hem heb (by
    intro r hr hrb
    obtain ⟨P, hP, hPe⟩ := hpo r hr hrb
    have h3 := proj_min (n := n) (hκc r hr hrb) (poly_span P hP)
    have h4 : ∀ η : S2, e (r • (η : E3)) = κ (r • (η : E3)) - ∑ a : WI n, (∫ ω : S2, κ (r • (ω : E3)) * res (ph a.1 a.2) ω ∂sigma2) * res (ph a.1 a.2) η := by
      intro η
      rw [he]; congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hco a r hr hrb, wav_polar F.k a.1 _ hr]; ring
    simp_rw [h4]
    refine h3.trans (int_le (fun η => ?_) fun η => sq_nonneg _)
    rw [← sq_abs]; have := hPe η; gcongr)
  have hzero : ∀ a : WI n, ∫ z, (wav F.k a.1 (ph a.1 a.2) z : ℂ) * (ψ : E3 → ℂ) z ∂(muR F.R) = 0 := fun a => by
    have h1 := h0 a
    have hs : Real.sqrt (alSq a.1 F.k F.R) ≠ 0 := (Real.sqrt_pos.mpr (alSq_pos a.1 F.hk hR F.hkR)).ne'
    have h2 : ∫ z, (wav F.k a.1 (ph a.1 a.2) z : ℂ) * (ψ : E3 → ℂ) z ∂(muR F.R) = (Real.sqrt (alSq a.1 F.k F.R) : ℂ) * pair (muR F.R) (F.h n a) ψ := by
      rw [pair_apply, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hv_ae F.k F.R F.R a, ae_restrict_mem measurableSet_ball] with z a1 a2
      have a1' : (F.h n a : E3 → ℂ) z = (hfun F.k F.R a z : ℂ) := a1
      rw [a1', hfun, indicator_of_mem a2, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      field_simp
    rw [h2, h1, mul_zero]
  have hψi : Integrable (ψ : E3 → ℂ) (muR F.R) := (Lp.memLp ψ).integrable (by norm_num)
  have hwi : ∀ a : WI n, Integrable (fun z => (c a : ℂ) * ((wav F.k a.1 (ph a.1 a.2) z : ℂ) * (ψ : E3 → ℂ) z)) (muR F.R) := by
    intro a
    refine Integrable.const_mul ?_ _
    obtain ⟨B, hB0, hB⟩ := wav_bd F.k a.1 (ph_cont a.1 a.2) F.R
    refine (hψi.norm.const_mul B).mono' ((Complex.measurable_ofReal.comp (wav_meas F.k a.1 (ph_cont _ _))).aestronglyMeasurable.mul hψi.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [norm_mul, Complex.norm_real]; have := hB z hz; exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hkey : ∫ z, (κ z : ℂ) * (ψ : E3 → ℂ) z ∂(muR F.R) = pair (muR F.R) E ψ := by
    rw [pair_apply]
    have a1 : ∫ z, (κ z : ℂ) * (ψ : E3 → ℂ) z ∂(muR F.R) =
        ∫ z, ((E : E3 → ℂ) z * (ψ : E3 → ℂ) z + ∑ a, (c a : ℂ) * ((wav F.k a.1 (ph a.1 a.2) z : ℂ) * (ψ : E3 → ℂ) z)) ∂(muR F.R) := by
      refine integral_congr_ae ?_
      filter_upwards [hE, ae_restrict_mem measurableSet_ball] with z b2 hz
      rw [b2]
      simp only [indicator_of_mem hz]
      rw [he]; push_cast
      rw [sub_mul, Finset.sum_mul]
      have : ∑ a, (c a : ℂ) * (wav F.k a.1 (ph a.1 a.2) z : ℂ) * (ψ : E3 → ℂ) z = ∑ a, (c a : ℂ) * ((wav F.k a.1 (ph a.1 a.2) z : ℂ) * (ψ : E3 → ℂ) z) :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [this]; ring
    rw [a1, integral_add (integrable_mul_L2 _ E ψ) (integrable_finsetSum _ fun a _ => hwi a), integral_finsetSum _ fun a _ => hwi a]
    simp_rw [integral_const_mul, hzero]; simp
  rw [hkey]
  refine (pair_le _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine le_of_sq_le_sq ?_ (by positivity)
  refine hEn.trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

theorem tail_im (F : FM) {B : ℝ} (hB : F.R ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ψ : XR F.R), (∀ a : WI n, pair (muR F.R) (F.h n a) ψ = 0) → ∀ w : E3, ‖w‖ ≤ B →
    ‖∫ z, (ks F.k w z : ℂ) * (ψ : E3 → ℂ) z ∂(muR F.R)‖ ≤ C * (1 / 4) ^ n * ‖ψ‖ := by
  have hR := F.hR
  obtain ⟨C, hC, H⟩ := ks_poly (k := F.k) (B := B) F.hk.le (hR.le.trans hB)
  refine ⟨Real.sqrt (F.R ^ 3 * (4 * Real.pi)) * C, by positivity, fun n ψ h0 w hw => ?_⟩
  have h1 := F.ker_tail (n := n) (κ := fun z => ks F.k w z) (ks_cont F.k w).measurable ⟨_, fun z _ => ks_bd F.hk.le w z⟩ (fun r _ _ => (ks_cont F.k w).comp (by fun_prop))
    (c := fun a => F.k * wav F.k a.1 (ph a.1 a.2) w) (fun a r hr _ => ks_swap F.hk a.1 (ph_SH _ _) w hr) (ε := C * (1 / 4) ^ (n + 1)) (by positivity)
    (fun r hr hrR => H w hw r hr.le (hrR.le.trans hB) n) h0
  refine h1.trans ?_
  have : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc _ ≤ Real.sqrt (F.R ^ 3 * (4 * Real.pi)) * (C * (1 / 4) ^ n) * ‖ψ‖ := by gcongr
    _ = _ := by ring

theorem tail_re1 (F : FM) {R' : ℝ} (hR' : 0 < R') (hRR : F.R ≤ R' / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ψ : XR F.R), (∀ a : WI n, pair (muR F.R) (F.h n a) ψ = 0) → ∀ w : E3, R' / 2 ≤ ‖w‖ → ‖w‖ ≤ R' →
    ‖∫ z, (kk F.k w z : ℂ) * (ψ : E3 → ℂ) z ∂(muR F.R)‖ ≤ C * (1 / 4) ^ n * ‖ψ‖ := by
  have hR := F.hR
  have hpi := Real.pi_pos
  obtain ⟨C, hC, H⟩ := kk_poly (k := F.k) (R := R') F.hk.le hR'
  refine ⟨Real.sqrt (F.R ^ 3 * (4 * Real.pi)) * C, by positivity, fun n ψ h0 w hw1 hw2 => ?_⟩
  have hd : ∀ z ∈ ball (0 : E3) F.R, R' / 4 ≤ dist w z := fun z hz => by
    rw [mem_ball_zero_iff] at hz
    have := norm_sub_norm_le w z
    rw [dist_eq_norm]; linarith
  have h1 := F.ker_tail (n := n) (κ := fun z => kk F.k w z) (kk_meas F.k w) ⟨(4 * Real.pi * (R' / 4))⁻¹, fun z hz => by
      have a1 := hd z hz
      have a2 : 0 < dist w z := lt_of_lt_of_le (by positivity) a1
      rw [kk, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi * dist w z), ← one_div]
      exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by positivity) (by gcongr)⟩ (fun r hr hrR => by
      unfold kk
      have hdc : Continuous fun η : S2 => dist w (r • (η : E3)) := continuous_const.dist (continuous_subtype_val.const_smul r)
      refine (Real.continuous_cos.comp (continuous_const.mul hdc)).div (continuous_const.mul hdc) fun η => ?_
      have a1 := hd (r • (η : E3)) (by rw [mem_ball_zero_iff, norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr]; exact hrR)
      have a2 : 0 < dist w (r • (η : E3)) := lt_of_lt_of_le (by positivity) a1
      exact (mul_pos (mul_pos (by norm_num) Real.pi_pos) a2).ne')
    (c := fun a => -(F.k * sby a.1 (F.k * ‖w‖)) * ph a.1 a.2 (‖w‖⁻¹ • w)) (fun a r hr hrR => by
      rw [Kre_swap F.hk a.1 (ph_SH _ _) hr (by linarith)]; ring) (ε := C * (1 / 4) ^ (n + 1)) (by positivity)
    (fun r hr hrR => H w hw1 hw2 r hr.le (hrR.le.trans hRR) n) h0
  refine h1.trans ?_
  have : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc _ ≤ Real.sqrt (F.R ^ 3 * (4 * Real.pi)) * (C * (1 / 4) ^ n) * ‖ψ‖ := by gcongr
    _ = _ := by ring

/-- Finitely many dyadic annuli. -/
theorem tail_re (F : FM) {d₀ B : ℝ} (hd₀ : 0 < d₀) (hRd : F.R ≤ d₀ / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ψ : XR F.R), (∀ a : WI n, pair (muR F.R) (F.h n a) ψ = 0) → ∀ w : E3, d₀ ≤ ‖w‖ → ‖w‖ ≤ B →
    ‖∫ z, (kk F.k w z : ℂ) * (ψ : E3 → ℂ) z ∂(muR F.R)‖ ≤ C * (1 / 4) ^ n * ‖ψ‖ := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, B / d₀ < 2 ^ N := pow_unbounded_of_one_lt _ (by norm_num)
  choose C hC H using fun i : ℕ => F.tail_re1 (R' := d₀ * 2 ^ (i + 1)) (by positivity) (by
    have : (1 : ℝ) ≤ 2 ^ (i + 1) := one_le_pow₀ (by norm_num)
    calc F.R ≤ d₀ / 100 := hRd
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_right hd₀.le this)
  refine ⟨∑ i ∈ Finset.range (N + 1), C i, Finset.sum_nonneg fun i _ => hC i, fun n ψ h0 w h1 h2 => ?_⟩
  have hw : 0 < ‖w‖ := hd₀.trans_le h1
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, P = fun i => ‖w‖ ≤ d₀ * 2 ^ (i + 1) := ⟨_, rfl⟩
  have hPN : P N := by
    rw [hP]; rw [div_lt_iff₀ hd₀] at hN
    calc ‖w‖ ≤ B := h2
      _ ≤ 2 ^ N * d₀ := hN.le
      _ ≤ _ := by rw [pow_succ]; have : (0 : ℝ) < 2 ^ N * d₀ := by positivity
                  linarith
  have hex : ∃ i, P i := ⟨N, hPN⟩
  haveI : DecidablePred P := Classical.decPred P
  obtain ⟨i, hi⟩ : ∃ i, i = Nat.find hex := ⟨_, rfl⟩
  have hi1 : P i := by rw [hi]; exact Nat.find_spec hex
  have hiN : i ≤ N := by rw [hi]; exact Nat.find_min' hex hPN
  have hlow : d₀ * 2 ^ (i + 1) / 2 ≤ ‖w‖ := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h]; norm_num; exact h1
    · have h3 : ¬ P (i - 1) := by rw [hi]; exact Nat.find_min hex (by rw [← hi]; omega)
      rw [hP] at h3
      have h4 : i - 1 + 1 = i := by omega
      simp only [h4, not_le] at h3
      rw [pow_succ]; linarith
  rw [hP] at hi1
  refine (H i n ψ h0 w hlow hi1).trans ?_
  have : C i ≤ ∑ i ∈ Finset.range (N + 1), C i := Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_range.mpr (by omega))
  gcongr

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.ks_swap
#print axioms PaperVerify.IM8.FM.tail_im
#print axioms PaperVerify.IM8.FM.tail_re
