import PaperVerify.IM8HsDeriv
import PaperVerify.IM8PowDeriv

/-!
# lem:size: the examples `ψ(ρ,z)cos(Nφ)` and their `H^n` upper bounds

`c > 0`, `ρ² = x₁² + x₂²`.
* `om c`: a smooth function on all of ℝ³, `‖om‖ ≤ 1`, equal to `(x₁ + i x₂)/ρ = e^{iφ}` where `ρ² ≥ c`;
* `EN ψ c N = ψ · (om c)^N`, `QN = Re(EN)`; `QN_polar`: `QN = ψ cos(Nφ)` where `ρ² ≥ c`;
* **`examples_upper`**: `ψ ∈ C_c^∞(ℝ³;ℝ)` ⇒ for every integer `n ≥ 0` there is `C` such that for all `N ≥ 1`
  `‖EN‖²_{H^n}, ‖QN‖²_{H^n} ≤ C N^{2n}`.
  Multiplying by `γN^{−s}` and taking `n = s` gives `‖q_N^±‖_{H^s} ≤ C_{s,ψ}γ` as in the paper.
-/

open MeasureTheory SchwartzMap
open scoped Real ContDiff

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

def rho2 (x : R3) : ℝ := x 0 ^ 2 + x 1 ^ 2

theorem rho2_nonneg (x : R3) : 0 ≤ rho2 x := by unfold rho2; positivity

theorem coord_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun x : R3 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem rho2_smooth : ContDiff ℝ ∞ rho2 := ((coord_smooth 0).pow 2).add ((coord_smooth 1).pow 2)

/-- The square of the denominator: equal to `ρ²` where `ρ² ≥ c`, and positive everywhere. -/
noncomputable def den (c : ℝ) (x : R3) : ℝ :=
  rho2 x + c * (1 - Real.smoothTransition (rho2 x / c))

theorem den_ge {c : ℝ} (hc : 0 < c) (x : R3) : rho2 x ≤ den c x := by
  have := Real.smoothTransition.le_one (rho2 x / c)
  unfold den; nlinarith

theorem den_pos {c : ℝ} (hc : 0 < c) (x : R3) : 0 < den c x := by
  rcases eq_or_lt_of_le (rho2_nonneg x) with h | h
  · unfold den; rw [← h, zero_div, Real.smoothTransition.zero_of_nonpos le_rfl]; linarith
  · exact h.trans_le (den_ge hc x)

theorem den_eq {c : ℝ} (hc : 0 < c) {x : R3} (hx : c ≤ rho2 x) : den c x = rho2 x := by
  unfold den
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hc).mpr hx)]; ring

theorem den_smooth (c : ℝ) : ContDiff ℝ ∞ (den c) :=
  rho2_smooth.add (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (rho2_smooth.div_const c))))

/-- Smooth extension of `e^{iφ}`. -/
noncomputable def om (c : ℝ) (x : R3) : ℂ :=
  ((den c x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)

theorem om_smooth {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (om c) := by
  have h1 : ContDiff ℝ ∞ (fun x => den c x ^ (-(1 / 2) : ℝ)) :=
    (den_smooth c).rpow_const_of_ne fun x => (den_pos hc x).ne'
  have hre : ∀ f : R3 → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (fun x => (f x : ℂ)) :=
    fun f hf => Complex.ofRealCLM.contDiff.comp hf
  exact (hre _ h1).mul ((hre _ (coord_smooth 0)).add ((hre _ (coord_smooth 1)).mul contDiff_const))

theorem norm_xy_sq (x : R3) : ‖(x 0 : ℂ) + (x 1 : ℂ) * Complex.I‖ ^ 2 = rho2 x := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; rfl

theorem om_norm_sq {c : ℝ} (hc : 0 < c) (x : R3) : ‖om c x‖ ^ 2 = rho2 x / den c x := by
  have hd := den_pos hc x
  rw [om, norm_mul, mul_pow, norm_xy_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
  norm_num
  rw [Real.rpow_neg_one]; ring

theorem om_norm_le {c : ℝ} (hc : 0 < c) (x : R3) : ‖om c x‖ ≤ 1 := by
  have h : ‖om c x‖ ^ 2 ≤ 1 := by
    rw [om_norm_sq hc, div_le_one (den_pos hc x)]; exact den_ge hc x
  nlinarith [norm_nonneg (om c x)]

theorem om_norm_one {c : ℝ} (hc : 0 < c) {x : R3} (hx : c ≤ rho2 x) : ‖om c x‖ = 1 := by
  have h : ‖om c x‖ ^ 2 = 1 := by
    rw [om_norm_sq hc, den_eq hc hx, div_self (hc.trans_le hx).ne']
  nlinarith [norm_nonneg (om c x)]

theorem om_polar {c r φ : ℝ} (hc : 0 < c) (hr : 0 < r) {x : R3} (h0 : x 0 = r * Real.cos φ)
    (h1 : x 1 = r * Real.sin φ) (hx : c ≤ rho2 x) : om c x = Complex.exp (φ * Complex.I) := by
  have hrho : rho2 x = r ^ 2 := by
    unfold rho2; rw [h0, h1]; nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [om, den_eq hc hx, hrho, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, h0, h1,
    Complex.exp_mul_I]
  norm_num
  rw [Real.rpow_neg_one]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast; field_simp

noncomputable def ENf (ψ : R3 → ℝ) (c : ℝ) (N : ℕ) (x : R3) : ℂ := (ψ x : ℂ) * om c x ^ N

/-- `z ↦ (Re z : ℂ)`. -/
noncomputable def reC : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

theorem reC_apply (z : ℂ) : reC z = (z.re : ℂ) := rfl

theorem reC_norm : ‖reC‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul, reC_apply, Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_re_le_norm z

variable {ψ : R3 → ℝ} {c : ℝ}

theorem ENf_smooth (hψ : ContDiff ℝ ∞ ψ) (hc : 0 < c) (N : ℕ) : ContDiff ℝ ∞ (ENf ψ c N) :=
  (Complex.ofRealCLM.contDiff.comp hψ).mul ((om_smooth hc).pow N)

theorem ENf_supp (hs : HasCompactSupport ψ) (N : ℕ) : HasCompactSupport (ENf ψ c N) := by
  refine hs.mono fun x hx => ?_
  rw [Function.mem_support] at hx ⊢
  intro h; exact hx (by simp [ENf, h])

noncomputable def EN (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c) (N : ℕ) :
    𝓢(R3, ℂ) := (ENf_supp (c := c) hs N).toSchwartzMap (ENf_smooth hψ hc N)

noncomputable def QN (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c) (N : ℕ) :
    𝓢(R3, ℂ) :=
  ((ENf_supp (c := c) hs N).comp_left (g := reC) (map_zero _)).toSchwartzMap
    (reC.contDiff.comp (ENf_smooth hψ hc N))

theorem EN_apply (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c) (N : ℕ) (x : R3) :
    EN hψ hs hc N x = (ψ x : ℂ) * om c x ^ N := rfl

theorem QN_apply (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c) (N : ℕ) (x : R3) :
    QN hψ hs hc N x = (((ψ x : ℂ) * om c x ^ N).re : ℂ) := rfl

/-- `QN = ψ cos(Nφ)` where `ρ² ≥ c`. -/
theorem QN_polar (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c) (N : ℕ)
    {r φ : ℝ} (hr : 0 < r) {x : R3} (h0 : x 0 = r * Real.cos φ) (h1 : x 1 = r * Real.sin φ)
    (hx : c ≤ rho2 x) : QN hψ hs hc N x = ((ψ x * Real.cos (N * φ) : ℝ) : ℂ) := by
  rw [QN_apply, om_polar hc hr h0 h1 hx, ← Complex.exp_nat_mul]
  congr 1
  rw [Complex.re_ofReal_mul, show (N : ℂ) * (φ * Complex.I) = ((N * φ : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- **`H^n` upper bound for the examples**. -/
theorem examples_upper (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (hc : 0 < c) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      hsq n (EN hψ hs hc N) ≤ C * (N : ℝ) ^ (2 * n) ∧
      hsq n (QN hψ hs hc N) ≤ C * (N : ℝ) ^ (2 * n) := by
  set K := tsupport ψ
  have hK : IsCompact K := hs
  have hψC : ContDiff ℝ ∞ (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  -- derivatives of each order are uniformly bounded on compact sets
  have hbd : ∀ f : R3 → ℂ, ContDiff ℝ ∞ f →
      ∃ B, 0 ≤ B ∧ ∀ j ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
    intro f hf
    have h1 : ∀ j : ℕ, ∃ B, 0 ≤ B ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
      intro j
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
        (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top) : Continuous
          (iteratedFDeriv ℝ j f)).continuousOn
      exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
    choose B hB0 hB using h1
    refine ⟨∑ j ∈ Finset.range (n + 1), B j, Finset.sum_nonneg fun j _ => hB0 j, fun j hj x hx => ?_⟩
    exact (hB j x hx).trans (Finset.single_le_sum (f := B) (fun j _ => hB0 j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  obtain ⟨A, hA0, hA⟩ := hbd _ hψC
  obtain ⟨B, hB0, hB⟩ := hbd _ (om_smooth hc)
  obtain ⟨C, hC0, hC⟩ := mul_pow_deriv_bound (E := R3) hA0 hB0 n
  have hE : ∀ N : ℕ, 1 ≤ N → ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (ENf ψ c N) x‖ ≤ C * (N : ℝ) ^ n := by
    intro N hN k hk x
    by_cases hx : x ∈ K
    · exact hC _ _ hψC (om_smooth hc) x (om_norm_le hc x) (fun j hj => hA j hj x hx)
        (fun j hj => hB j hj x hx) k hk N hN
    · have hsub : tsupport (ENf ψ c N) ⊆ K :=
        closure_mono fun y hy => by
          rw [Function.mem_support] at hy ⊢
          intro h; exact hy (by simp [ENf, h])
      have : iteratedFDeriv ℝ k (ENf ψ c N) x = 0 := by
        by_contra hne
        exact hx (hsub (support_iteratedFDeriv_subset k hne))
      rw [this, norm_zero]; positivity
  have hQ : ∀ N : ℕ, 1 ≤ N → ∀ k ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ k (reC ∘ ENf ψ c N) x‖ ≤ C * (N : ℝ) ^ n := by
    intro N hN k hk x
    calc _ ≤ ‖reC‖ * ‖iteratedFDeriv ℝ k (ENf ψ c N) x‖ :=
          reC.norm_iteratedFDeriv_comp_left (ENf_smooth hψ hc N).contDiffAt (by exact_mod_cast le_top)
      _ ≤ 1 * (C * (N : ℝ) ^ n) := mul_le_mul reC_norm (hE N hN k hk x) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h0 : ∀ x, x ∉ K → ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  refine ⟨(1 + (Module.finrank ℝ R3 : ℝ)) ^ n * (C ^ 2 * volume.real K), by positivity,
    fun N hN => ⟨?_, ?_⟩⟩
  · refine (hsq_le_of_deriv hK (by positivity) n (EN hψ hs hc N)
      (fun x hx => by rw [EN_apply, h0 x hx]; simp) (hE N hN)).trans (le_of_eq ?_)
    ring
  · refine (hsq_le_of_deriv hK (by positivity) n (QN hψ hs hc N)
      (fun x hx => by rw [QN_apply, h0 x hx]; simp) (hQ N hN)).trans (le_of_eq ?_)
    ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.QN_polar
#print axioms PaperVerify.IM8.examples_upper
