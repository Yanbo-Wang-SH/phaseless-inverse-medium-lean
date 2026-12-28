import PaperVerify.IM8ExamplesLow
import PaperVerify.IM8Interp

/-!
# lem:size

`hsr t f = ∫(1+‖2πξ‖²)^t‖𝓕f‖²`, `t` real, is `‖f‖²_{H^t(ℝ³)}` in the paper (unitary Fourier transform, `η = 2πξ`).
* `hsr_nat`: agrees with `hsq` for integer order; `hsr_smul`; `hsr_interp`: log-convexity in `t`;
* `lower_of_convex`: `x₀ ≤ C`, `x₂ ≤ CN⁴`, `x₁ ≥ cN²` and log-convexity give `x_t ≥ c′N^{2t}` (`t ≥ 0`);
* **`lem_size`**: `ψ ∈ C_c^∞(ℝ³;ℝ)` axially symmetric, nonzero, supported in `{ρ² ≥ c}`, `s` a positive integer,
  `k, M > 0` ⇒ there is `γ > 0` such that, for all `N ≥ 1`, `q_N^± = ±γN^{−s}ψcos(Nφ)` is real-valued, is 0 where
  `ψ = 0`, and satisfies `‖q_N^±‖_{H^s} ≤ M` and `1 + q_N^±/k² ≥ 1/2`; and for every `t ≥ 0` there is `c_t > 0`
  with `‖q_N^+ − q_N^-‖_{H^t} ≥ c_t N^{t−s}`, which is (eq:lo1).
-/

open MeasureTheory SchwartzMap FourierTransform
open scoped Real ContDiff ENNReal

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

noncomputable def wt (ξ : R3) : ℝ := 1 + ‖(2 * π) • ξ‖ ^ 2

theorem wt_ge (ξ : R3) : 1 ≤ wt ξ := by unfold wt; nlinarith [sq_nonneg ‖(2 * π) • ξ‖]
theorem wt_pos (ξ : R3) : 0 < wt ξ := lt_of_lt_of_le one_pos (wt_ge ξ)
theorem wt_cont : Continuous wt := by unfold wt; fun_prop

/-- `‖f‖²_{H^t}` as in the paper, `t` real. -/
noncomputable def hsr (t : ℝ) (f : 𝓢(R3, ℂ)) : ℝ := ∫ ξ, wt ξ ^ t * ‖𝓕 f ξ‖ ^ 2

theorem hsr_nat (n : ℕ) (f : 𝓢(R3, ℂ)) : hsr n f = hsq n f := by
  unfold hsr hsq; simp_rw [Real.rpow_natCast]; rfl

theorem hsr_integrand_cont (t : ℝ) (f : 𝓢(R3, ℂ)) :
    Continuous fun ξ => wt ξ ^ t * ‖𝓕 f ξ‖ ^ 2 :=
  (wt_cont.rpow_const fun ξ => Or.inl (wt_pos ξ).ne').mul ((𝓕 f).continuous.norm.pow 2)

theorem hsr_integrable (t : ℝ) (f : 𝓢(R3, ℂ)) :
    Integrable fun ξ => wt ξ ^ t * ‖𝓕 f ξ‖ ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_ge t
  refine (hsq_eq_DN_aux n f).1.mono' (hsr_integrand_cont t f).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  have h0 := wt_pos ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc wt ξ ^ t ≤ wt ξ ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (wt_ge ξ) hn
    _ = _ := Real.rpow_natCast _ _

theorem hsr_nonneg (t : ℝ) (f : 𝓢(R3, ℂ)) : 0 ≤ hsr t f :=
  integral_nonneg fun ξ => mul_nonneg (Real.rpow_nonneg (wt_pos ξ).le _) (sq_nonneg _)

theorem hsr_smul (t a : ℝ) (f : 𝓢(R3, ℂ)) : hsr t ((a : ℂ) • f) = a ^ 2 * hsr t f := by
  unfold hsr
  rw [← integral_const_mul]
  congr 1; funext ξ
  have : 𝓕 ((a : ℂ) • f) ξ = (a : ℂ) • 𝓕 f ξ := by rw [FourierTransform.fourier_smul]; rfl
  rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring

theorem hsr_lint (t : ℝ) (f : 𝓢(R3, ℂ)) :
    ∫⁻ ξ, ENNReal.ofReal (wt ξ) ^ t * ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2) = ENNReal.ofReal (hsr t f) := by
  unfold hsr
  rw [ofReal_integral_eq_lintegral_ofReal (hsr_integrable t f) (Filter.Eventually.of_forall
    fun ξ => mul_nonneg (Real.rpow_nonneg (wt_pos ξ).le _) (sq_nonneg _))]
  congr 1; funext ξ
  rw [ENNReal.ofReal_rpow_of_pos (wt_pos ξ), ENNReal.ofReal_mul (Real.rpow_nonneg (wt_pos ξ).le _)]

/-- Log-convexity. -/
theorem hsr_interp (f : 𝓢(R3, ℂ)) {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 < θ) (h1 : θ < 1) :
    hsr (θ * a + (1 - θ) * b) f ≤ hsr a f ^ θ * hsr b f ^ (1 - θ) := by
  have h := interp_lintegral (volume : Measure R3)
    (w := fun ξ => ENNReal.ofReal (wt ξ)) (g := fun ξ => ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2))
    (ENNReal.measurable_ofReal.comp wt_cont.measurable).aemeasurable
    (ENNReal.measurable_ofReal.comp ((𝓕 f).continuous.norm.pow 2).measurable).aemeasurable
    ha hb h0 h1
  rw [hsr_lint, hsr_lint, hsr_lint, ENNReal.ofReal_rpow_of_nonneg (hsr_nonneg _ _) h0.le,
    ENNReal.ofReal_rpow_of_nonneg (hsr_nonneg _ _) (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hsr_nonneg _ _) _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (hsr_nonneg _ _) _)
    (Real.rpow_nonneg (hsr_nonneg _ _) _))).mp h

/-- Estimates of orders 0, 1, 2 give lower bounds for all orders `t ≥ 0`. -/
theorem lower_of_convex {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {t : ℝ} (ht : 0 ≤ t) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ (f : 𝓢(R3, ℂ)) (N : ℝ), 1 ≤ N → hsr 0 f ≤ C → hsr 2 f ≤ C * N ^ (4 : ℝ) →
      c * N ^ (2 : ℝ) ≤ hsr 1 f → c' * N ^ (2 * t) ≤ hsr t f := by
  rcases lt_trichotomy t 1 with h | h | h
  · refine ⟨c ^ (2 - t) / C ^ (1 - t), by positivity, fun f N hN _ h2 h1 => ?_⟩
    have hN0 : 0 < N := by linarith
    have hθ0 : 0 < 1 / (2 - t) := by apply one_div_pos.mpr; linarith
    have hθ1 : 1 / (2 - t) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hi := hsr_interp f ht (by norm_num : (0 : ℝ) ≤ 2) hθ0 hθ1
    have e1 : 1 / (2 - t) * t + (1 - 1 / (2 - t)) * 2 = 1 := by
      have : 2 - t ≠ 0 := by linarith
      field_simp; ring
    rw [e1] at hi
    have hx := hsr_nonneg t f
    have h3 : c * N ^ (2 : ℝ) ≤ hsr t f ^ (1 / (2 - t)) * (C * N ^ (4 : ℝ)) ^ (1 - 1 / (2 - t)) :=
      (h1.trans hi).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hsr_nonneg _ _) h2 (by linarith)) (Real.rpow_nonneg hx _))
    have h4 := Real.rpow_le_rpow (by positivity) h3 (by linarith : (0 : ℝ) ≤ 2 - t)
    rw [Real.mul_rpow hc.le (by positivity), Real.mul_rpow (Real.rpow_nonneg hx _) (by positivity),
      ← Real.rpow_mul hx, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ C * N ^ (4 : ℝ)),
      ← Real.rpow_mul hN0.le] at h4
    have e2 : 1 / (2 - t) * (2 - t) = 1 := by
      have : 2 - t ≠ 0 := by linarith
      field_simp
    have e3 : (1 - 1 / (2 - t)) * (2 - t) = 1 - t := by rw [sub_mul, e2]; ring
    rw [e2, e3, Real.rpow_one, Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hN0.le] at h4
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have e4 : N ^ (2 * (2 - t)) = N ^ (2 * t) * N ^ (4 * (1 - t)) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    rw [e4] at h4
    have hp : 0 < N ^ (4 * (1 - t)) := by positivity
    refine le_of_mul_le_mul_right ?_ hp
    calc _ = c ^ (2 - t) * (N ^ (2 * t) * N ^ (4 * (1 - t))) := by ring
      _ ≤ _ := h4
      _ = _ := by ring
  · subst h
    exact ⟨c, hc, fun f N _ _ _ h1 => by simpa using h1⟩
  · refine ⟨c ^ t / C ^ (t - 1), by positivity, fun f N hN h0 _ h1 => ?_⟩
    have hN0 : 0 < N := by linarith
    have ht0 : 0 < t := by linarith
    have hθ0 : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one ht0]; exact h
    have hθ1 : 1 - 1 / t < 1 := by have : 0 < 1 / t := by positivity
                                   linarith
    have hi := hsr_interp f le_rfl ht hθ0 hθ1
    have e1 : (1 - 1 / t) * 0 + (1 - (1 - 1 / t)) * t = 1 := by field_simp; ring
    have e0 : 1 - (1 - 1 / t) = 1 / t := by ring
    rw [e1, e0] at hi
    have hx := hsr_nonneg t f
    have h3 : c * N ^ (2 : ℝ) ≤ C ^ (1 - 1 / t) * hsr t f ^ (1 / t) :=
      (h1.trans hi).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hsr_nonneg _ _) h0 hθ0.le) (Real.rpow_nonneg hx _))
    have h4 := Real.rpow_le_rpow (by positivity) h3 ht
    rw [Real.mul_rpow hc.le (by positivity), Real.mul_rpow (by positivity) (Real.rpow_nonneg hx _),
      ← Real.rpow_mul hx, ← Real.rpow_mul hC.le, ← Real.rpow_mul hN0.le] at h4
    have e2 : 1 / t * t = 1 := by field_simp
    have e3 : (1 - 1 / t) * t = t - 1 := by rw [sub_mul, e2]; ring
    rw [e2, e3, Real.rpow_one] at h4
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- **lem:size**. -/
theorem lem_size {ψ : R3 → ℝ} {c : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c)
    (hax : ∀ α x, ψ (rotFun α x) = ψ x) (hsupp : ∀ x, ψ x ≠ 0 → c ≤ rho2 x) (hne : ∃ x, ψ x ≠ 0)
    (s : ℕ) {k M : ℝ} (hk : 0 < k) (hM : 0 < M) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ qp qm : ℕ → 𝓢(R3, ℂ),
      (∀ N x, qp N x = ((γ * (N : ℝ) ^ (-(s : ℝ)) * (ENf ψ c N x).re : ℝ) : ℂ)) ∧
      (∀ N, qm N = -qp N) ∧
      (∀ N, 1 ≤ N → ∀ r φ : ℝ, 0 < r → ∀ x : R3, x 0 = r * Real.cos φ → x 1 = r * Real.sin φ →
        c ≤ rho2 x → qp N x = ((γ * (N : ℝ) ^ (-(s : ℝ)) * (ψ x * Real.cos (N * φ)) : ℝ) : ℂ)) ∧
      (∀ N, 1 ≤ N → hsr s (qp N) ≤ M ^ 2 ∧ hsr s (qm N) ≤ M ^ 2) ∧
      (∀ N, 1 ≤ N → ∀ x, 1 / 2 ≤ 1 + (qp N x).re / k ^ 2 ∧ 1 / 2 ≤ 1 + (qm N x).re / k ^ 2) ∧
      ∀ t : ℝ, 0 ≤ t → ∃ ct : ℝ, 0 < ct ∧ ∀ N : ℕ, 1 ≤ N →
        ct * (N : ℝ) ^ (t - s) ≤ Real.sqrt (hsr t (qp N - qm N)) := by
  obtain ⟨Cs, hCs0, hCs⟩ := examples_upper (c := c) hψ hs hc s
  obtain ⟨C0, hC00, hC0⟩ := examples_upper (c := c) hψ hs hc 0
  obtain ⟨C2, hC20, hC2⟩ := examples_upper (c := c) hψ hs hc 2
  obtain ⟨S, hS⟩ := hs.exists_bound_of_continuous hψ.continuous
  obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
  obtain ⟨x0, hx0⟩ := hne
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS x0)
  have hR' : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ |R| + 1 := fun x hx =>
    (hR x (subset_tsupport _ hx)).trans (by linarith [le_abs_self R])
  have hI : 0 < ∫ x, ψ x ^ 2 := by
    have hcont : Continuous fun x => ψ x ^ 2 := hψ.continuous.pow 2
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ (fun x => sq_nonneg _)
      (x := x0) (pow_ne_zero 2 hx0)
    exact hs.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  set γ := min (M / (Real.sqrt Cs + 1)) (k ^ 2 / (2 * (S + 1)))
  have hsq0 : 0 ≤ Real.sqrt Cs := Real.sqrt_nonneg _
  have hγ : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ1 : γ * Real.sqrt Cs ≤ M := by
    have h1 : γ ≤ M / (Real.sqrt Cs + 1) := min_le_left _ _
    have h2 : γ * (Real.sqrt Cs + 1) ≤ M := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hγ2 : γ * S ≤ k ^ 2 / 2 := by
    have h1 : γ ≤ k ^ 2 / (2 * (S + 1)) := min_le_right _ _
    have h2 : γ * (2 * (S + 1)) ≤ k ^ 2 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  set a : ℕ → ℝ := fun N => γ * (N : ℝ) ^ (-(s : ℝ))
  have ha0 : ∀ N : ℕ, 0 ≤ a N := fun N => by positivity
  set qp : ℕ → 𝓢(R3, ℂ) := fun N => (a N : ℂ) • QN hψ hs hc N
  have hval : ∀ N x, qp N x = ((a N * (ENf ψ c N x).re : ℝ) : ℂ) := fun N x => by
    show (a N : ℂ) • ((ENf ψ c N x).re : ℂ) = _
    rw [smul_eq_mul]; push_cast; ring
  have hneg : ∀ (t : ℝ) (f : 𝓢(R3, ℂ)), hsr t (-f) = hsr t f := fun t f => by
    have : -f = ((-1 : ℝ) : ℂ) • f := by simp
    rw [this, hsr_smul]; ring
  have hup : ∀ N : ℕ, 1 ≤ N → hsr s (qp N) ≤ M ^ 2 := by
    intro N hN
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : hsr s (qp N) = a N ^ 2 * hsq s (QN hψ hs hc N) := by rw [hsr_smul, hsr_nat]
    have h2 : a N ^ 2 * (N : ℝ) ^ (2 * s) = γ ^ 2 := by
      simp only [a]
      rw [mul_pow, Real.rpow_neg hNp.le, Real.rpow_natCast, pow_mul']
      field_simp
    calc hsr s (qp N) ≤ a N ^ 2 * (Cs * (N : ℝ) ^ (2 * s)) := by
          rw [h1]; exact mul_le_mul_of_nonneg_left (hCs N hN).2 (sq_nonneg _)
      _ = a N ^ 2 * (N : ℝ) ^ (2 * s) * Cs := by ring
      _ = γ ^ 2 * Cs := by rw [h2]
      _ = (γ * Real.sqrt Cs) ^ 2 := by rw [mul_pow γ (Real.sqrt Cs) 2, Real.sq_sqrt hCs0]
      _ ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hγ1 2
  have hsup : ∀ N : ℕ, 1 ≤ N → ∀ x, |(qp N x).re| ≤ k ^ 2 / 2 := by
    intro N hN x
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [hval, Complex.ofReal_re, abs_mul, abs_of_nonneg (ha0 N)]
    have h1 : a N ≤ γ := by
      have : (N : ℝ) ^ (-(s : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN1 (by simp)
      calc a N ≤ γ * 1 := mul_le_mul_of_nonneg_left this hγ.le
        _ = γ := mul_one _
    have h2 : |(ENf ψ c N x).re| ≤ S := by
      refine (Complex.abs_re_le_norm _).trans ?_
      unfold ENf
      rw [norm_mul, norm_pow, Complex.norm_real]
      calc ‖ψ x‖ * ‖om c x‖ ^ N ≤ S * 1 := mul_le_mul (hS x)
            (pow_le_one₀ (norm_nonneg _) (om_norm_le hc x)) (by positivity) hS0
        _ = S := mul_one _
    calc a N * |(ENf ψ c N x).re| ≤ γ * S := mul_le_mul h1 h2 (abs_nonneg _) hγ.le
      _ ≤ _ := hγ2
  refine ⟨γ, hγ, qp, fun N => -qp N, hval, fun N => rfl, ?_, fun N hN => ⟨hup N hN, ?_⟩, ?_, ?_⟩
  · intro N _ r φ hr x h0 h1 hx
    have h := QN_polar hψ hs hc N hr h0 h1 hx
    show (a N : ℂ) • QN hψ hs hc N x = _
    rw [h, smul_eq_mul]; push_cast; simp only [a]; push_cast; ring
  · rw [hneg]; exact hup N hN
  · intro N hN x
    have h := abs_le.mp (hsup N hN x)
    have hk2 : 0 < k ^ 2 := by positivity
    have hn : ((-qp N) x).re = -(qp N x).re := by simp
    constructor
    · have : -(1 / 2) ≤ (qp N x).re / k ^ 2 := by rw [le_div_iff₀ hk2]; linarith [h.1]
      linarith
    · have : -(1 / 2) ≤ ((-qp N) x).re / k ^ 2 := by rw [hn, le_div_iff₀ hk2]; linarith [h.2]
      linarith
  · intro t ht
    have hRp : 0 < (|R| + 1) ^ 2 := by positivity
    obtain ⟨c', hc', hlow⟩ := lower_of_convex
      (c := (∫ x, ψ x ^ 2) / 2 / (|R| + 1) ^ 2) (C := C0 + C2 + 1) (by positivity) (by linarith) ht
    refine ⟨2 * γ * Real.sqrt c', by positivity, fun N hN => ?_⟩
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hQt : c' * (N : ℝ) ^ (2 * t) ≤ hsr t (QN hψ hs hc N) := by
      refine hlow _ N hN1 ?_ ?_ ?_
      · have h := (hC0 N hN).2
        have e : hsr 0 (QN hψ hs hc N) = hsq 0 (QN hψ hs hc N) := by
          simpa using hsr_nat 0 (QN hψ hs hc N)
        rw [e]; simp only [mul_zero, pow_zero, mul_one] at h; linarith
      · have h := (hC2 N hN).2
        have e : hsr 2 (QN hψ hs hc N) = hsq 2 (QN hψ hs hc N) := by
          simpa using hsr_nat 2 (QN hψ hs hc N)
        have e4 : (N : ℝ) ^ (4 : ℝ) = (N : ℝ) ^ (2 * 2) := by
          rw [← Real.rpow_natCast]; norm_num
        rw [e, e4]
        exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · have h := examples_lower hψ hs hc hax hsupp hR' hN
        have e : hsr 1 (QN hψ hs hc N) = hsq 1 (QN hψ hs hc N) := by
          simpa using hsr_nat 1 (QN hψ hs hc N)
        rw [e, div_mul_eq_mul_div, div_le_iff₀ hRp, Real.rpow_two]
        linarith
    have hdiff : qp N - -qp N = ((2 * a N : ℝ) : ℂ) • QN hψ hs hc N := by
      simp only [qp]; rw [sub_neg_eq_add, ← add_smul]; congr 1; push_cast; ring
    rw [hdiff, hsr_smul]
    apply Real.le_sqrt_of_sq_le
    have e : (2 * γ * Real.sqrt c' * (N : ℝ) ^ (t - s)) ^ 2 =
        (2 * a N) ^ 2 * (c' * (N : ℝ) ^ (2 * t)) := by
      have e1 : (N : ℝ) ^ (t - s) = (N : ℝ) ^ t * (N : ℝ) ^ (-(s : ℝ)) := by
        rw [← Real.rpow_add hNp]; congr 1
      have e2 : (N : ℝ) ^ (2 * t) = ((N : ℝ) ^ t) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]; congr 1; push_cast; ring
      rw [e1, e2]; simp only [a]
      rw [mul_pow, mul_pow (2 * γ), Real.sq_sqrt hc'.le]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hQt (sq_nonneg _)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.hsr_interp
#print axioms PaperVerify.IM8.lower_of_convex
#print axioms PaperVerify.IM8.lem_size
