import PaperVerify.IM8StLowB
import PaperVerify.IM8TaylorRem
import PaperVerify.IM8PlPoint

/-!
# The transmission tail (`ss:transmission`)

**`tail_dual`**: `ψ ∈ L²(B_b)` orthogonal to all columns of `H_b` of order `≤ n` ⇒ `|(Vψ)(w)| ≤ C 2^{-n}‖ψ‖` on the
outer annulus. By transposition this is equivalent to the paper's bound `O(e^{-c₀n})` in `L²` for the omitted
incoming tail on `B_b`. Proof: approximate `ω ↦ Re Φ(w - rω)` on the unit sphere by polynomials of degree `n`
(Taylor expansion in `(w-rω)² - |w|²`); the projection onto spherical harmonics is the best approximation.
-/

open MeasureTheory Metric Set
open PaperVerify.IM3 PaperVerify.PDE
open scoped NNReal

namespace PaperVerify.IM8

theorem rpow_half_real {s : ℝ} (hs : 0 ≤ s) : ((s : ℂ)) ^ (((1 / 2 : ℝ)) : ℂ) = (Real.sqrt s : ℂ) := by
  rw [← Complex.ofReal_cpow hs, Real.sqrt_eq_rpow]

/-- One-dimensional Taylor approximation. -/
theorem tl_poly {k R : ℝ} (hk : 0 ≤ k) (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s0 : ℝ, R ^ 2 / 4 ≤ s0 → s0 ≤ R ^ 2 → ∀ K : ℕ, ∃ c : ℕ → ℝ,
    ∀ x : ℝ, |x| ≤ s0 / 8 → |Real.cos (k * Real.sqrt (s0 + x)) / (4 * Real.pi * Real.sqrt (s0 + x)) - ∑ m ∈ Finset.range K, c m * x ^ m| ≤ C * (1 / 4) ^ K := by
  have hpi := Real.pi_pos
  obtain ⟨M, hM⟩ : ∃ M, M = Real.exp (k * (2 * R)) / (4 * Real.pi * (R / 4)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨M * 2, by positivity, fun s0 h1 h2 K => ?_⟩
  have hs0 : 0 < s0 := lt_of_lt_of_le (by positivity) h1
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, ∀ ζ, f ζ = Complex.exp (Complex.I * k * (s0 + ζ) ^ (((1 / 2 : ℝ)) : ℂ)) / (4 * Real.pi * (s0 + ζ) ^ (((1 / 2 : ℝ)) : ℂ)) := ⟨_, fun _ => rfl⟩
  have hre : ∀ ζ : ℂ, ‖ζ‖ ≤ s0 / 2 → s0 / 2 ≤ ((s0 : ℂ) + ζ).re ∧ s0 / 2 ≤ ‖(s0 : ℂ) + ζ‖ ∧ ‖(s0 : ℂ) + ζ‖ ≤ 3 / 2 * s0 := by
    intro ζ hζ
    have a1 := Complex.abs_re_le_norm ζ
    have a2 := neg_abs_le ζ.re
    have a3 : s0 / 2 ≤ ((s0 : ℂ) + ζ).re := by rw [Complex.add_re, Complex.ofReal_re]; linarith
    refine ⟨a3, a3.trans (Complex.re_le_norm _), ?_⟩
    have := norm_add_le (s0 : ℂ) ζ
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at this; linarith
  have hhalf : ∀ ζ : ℂ, ‖ζ‖ ≤ s0 / 2 → R / 4 ≤ ‖((s0 : ℂ) + ζ) ^ (((1 / 2 : ℝ)) : ℂ)‖ ∧ ‖((s0 : ℂ) + ζ) ^ (((1 / 2 : ℝ)) : ℂ)‖ ≤ 2 * R := by
    intro ζ hζ
    obtain ⟨-, b1, b2⟩ := hre ζ hζ
    rw [norm_half_pow, ← Real.sqrt_eq_rpow]
    constructor
    · apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg R]
    · rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg R]
  have hfd : ∀ ζ : ℂ, ‖ζ‖ ≤ s0 / 2 → DifferentiableAt ℂ f ζ := by
    intro ζ hζ
    have hsl : (s0 : ℂ) + ζ ∈ Complex.slitPlane := Or.inl (lt_of_lt_of_le (by positivity) (hre ζ hζ).1)
    have h3 : DifferentiableAt ℂ (fun ζ : ℂ => ((s0 : ℂ) + ζ) ^ (((1 / 2 : ℝ)) : ℂ)) ζ :=
      DifferentiableAt.cpow_const (by fun_prop) hsl
    have h4 : (4 * (Real.pi : ℂ) * ((s0 : ℂ) + ζ) ^ (((1 / 2 : ℝ)) : ℂ)) ≠ 0 := by
      have : ((s0 : ℂ) + ζ) ^ (((1 / 2 : ℝ)) : ℂ) ≠ 0 := by
        rw [← norm_pos_iff]; exact lt_of_lt_of_le (by positivity) (hhalf ζ hζ).1
      have h5 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      exact mul_ne_zero (mul_ne_zero (by norm_num) h5) this
    have e : f = fun ζ => Complex.exp (Complex.I * k * (s0 + ζ) ^ (((1 / 2 : ℝ)) : ℂ)) / (4 * Real.pi * (s0 + ζ) ^ (((1 / 2 : ℝ)) : ℂ)) := funext hf
    rw [e]
    exact ((h3.const_mul _).cexp).div (h3.const_mul _) h4
  have hfb : ∀ ζ : ℂ, ‖ζ‖ ≤ s0 / 2 → ‖f ζ‖ ≤ M := by
    intro ζ hζ
    obtain ⟨b1, b2⟩ := hhalf ζ hζ
    rw [hf, norm_div, hM]
    have a1 : ‖Complex.exp (Complex.I * k * ((s0 : ℂ) + ζ) ^ (((1 / 2 : ℝ)) : ℂ))‖ ≤ Real.exp (k * (2 * R)) := by
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
      gcongr
    have a2 : 4 * Real.pi * (R / 4) ≤ ‖4 * (Real.pi : ℂ) * ((s0 : ℂ) + ζ) ^ (((1 / 2 : ℝ)) : ℂ)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
      have : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [this]; gcongr
    exact div_le_div₀ (by positivity) a1 (by positivity) a2
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ : ℝ≥0, (ϱ : ℝ) = s0 / 2 := ⟨⟨s0 / 2, by positivity⟩, rfl⟩
  have hϱ0 : 0 < ϱ := by have : (0 : ℝ) < ϱ := by rw [hϱ]; positivity
                         exact_mod_cast this
  have hdc : DiffContOnCl ℂ f (ball 0 ϱ) := by
    refine ⟨fun ζ hζ => (hfd ζ ?_).differentiableWithinAt, fun ζ hζ => (hfd ζ ?_).continuousAt.continuousWithinAt⟩
    · rw [mem_ball_zero_iff, hϱ] at hζ; exact hζ.le
    · rw [closure_ball _ (by exact_mod_cast hϱ0.ne'), mem_closedBall_zero_iff, hϱ] at hζ; exact hζ
  refine ⟨fun m => (cauchyPowerSeries f 0 ϱ m fun _ => 1).re, fun x hx => ?_⟩
  have h3 := taylor_rem (r := s0 / 8) hϱ0 hdc (fun z hz => hfb z (by rw [mem_sphere_zero_iff_norm, hϱ] at hz; exact hz.le)) (by positivity)
    (by rw [hϱ]; linarith) K (t := (x : ℂ)) (by rw [Complex.norm_real]; exact hx)
  have e1 : s0 / 8 / (ϱ : ℝ) = 1 / 4 := by rw [hϱ]; field_simp; norm_num
  rw [e1] at h3
  have hxs : 0 ≤ s0 + x := by have := (abs_le.mp hx).1; linarith
  have e2 : (f x).re = Real.cos (k * Real.sqrt (s0 + x)) / (4 * Real.pi * Real.sqrt (s0 + x)) := by
    have e3 : ((s0 : ℂ) + (x : ℂ)) ^ (((1 / 2 : ℝ)) : ℂ) = (Real.sqrt (s0 + x) : ℂ) := by rw [← Complex.ofReal_add, rpow_half_real hxs]
    rw [hf, e3]
    have e4 : (4 * (Real.pi : ℂ) * (Real.sqrt (s0 + x) : ℂ)) = ((4 * Real.pi * Real.sqrt (s0 + x) : ℝ) : ℂ) := by push_cast; ring
    have e5 : Complex.I * (k : ℂ) * (Real.sqrt (s0 + x) : ℂ) = ((k * Real.sqrt (s0 + x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e4, e5, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
  have e6 : (∑ m ∈ Finset.range K, cauchyPowerSeries f 0 ϱ m fun _ => (x : ℂ)).re = ∑ m ∈ Finset.range K, (cauchyPowerSeries f 0 ϱ m fun _ => 1).re * x ^ m := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h4 : (cauchyPowerSeries f 0 ϱ m fun _ => (x : ℂ)) = (x : ℂ) ^ m * cauchyPowerSeries f 0 ϱ m fun _ => 1 := by
      have := (cauchyPowerSeries f 0 ϱ m).map_smul_univ (fun _ => (x : ℂ)) fun _ => 1
      simpa using this
    rw [h4, ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_comm]
  rw [← e2, ← e6, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (h3.trans ?_)
  have hp : 0 ≤ M * (1 / 4 : ℝ) ^ K := by positivity
  rw [div_le_iff₀ (by norm_num)]; nlinarith [hp]

/-- The projection onto spherical harmonics is the best approximation. -/
theorem proj_min {n : ℕ} {f p : S2 → ℝ} (hf : Continuous f) (hp : p ∈ Submodule.span ℝ (Set.range fun a : WI n => res (ph a.1 a.2))) :
    ∫ η, (f η - ∑ a : WI n, (∫ ω, f ω * res (ph a.1 a.2) ω ∂sigma2) * res (ph a.1 a.2) η) ^ 2 ∂sigma2 ≤ ∫ η, (f η - p η) ^ 2 ∂sigma2 := by
  have hY : ∀ a : WI n, Continuous (res (ph a.1 a.2)) := fun a => res_cont (ph_SH _ _)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
  obtain ⟨b, hb⟩ : ∃ b : WI n → ℝ, ∀ a, b a = ∫ ω, f ω * res (ph a.1 a.2) ω ∂sigma2 := ⟨_, fun _ => rfl⟩
  have key : ∀ d : WI n → ℝ, ∫ η, (f η - ∑ a, d a * res (ph a.1 a.2) η) ^ 2 ∂sigma2 = (∫ η, f η ^ 2 ∂sigma2) - 2 * ∑ a, d a * b a + ∑ a, d a ^ 2 := by
    intro d
    have e : ∀ η, (f η - ∑ a, d a * res (ph a.1 a.2) η) ^ 2 = f η ^ 2 - ∑ a, 2 * d a * (f η * res (ph a.1 a.2) η) +
        ∑ a, ∑ a', d a * d a' * (res (ph a.1 a.2) η * res (ph a'.1 a'.2) η) := by
      intro η
      have e1 : (∑ a, d a * res (ph a.1 a.2) η) ^ 2 = ∑ a, ∑ a', d a * d a' * (res (ph a.1 a.2) η * res (ph a'.1 a'.2) η) := by
        rw [pow_two, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
      have e2 : ∑ a, 2 * d a * (f η * res (ph a.1 a.2) η) = 2 * f η * ∑ a, d a * res (ph a.1 a.2) η := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [← e1, e2]; ring
    have i1 : Integrable (fun η => f η ^ 2) sigma2 := integrable_S2 (hf.pow 2)
    have i2 : ∀ a : WI n, Integrable (fun η => 2 * d a * (f η * res (ph a.1 a.2) η)) sigma2 := fun a => (integrable_S2 (hf.mul (hY a))).const_mul _
    have i3 : ∀ a a' : WI n, Integrable (fun η => d a * d a' * (res (ph a.1 a.2) η * res (ph a'.1 a'.2) η)) sigma2 := fun a a' =>
      (integrable_S2 ((hY a).mul (hY a'))).const_mul _
    simp_rw [e]
    rw [integral_add (μ := sigma2) (f := fun η => f η ^ 2 - ∑ a, 2 * d a * (f η * res (ph a.1 a.2) η))
        (g := fun η => ∑ a, ∑ a', d a * d a' * (res (ph a.1 a.2) η * res (ph a'.1 a'.2) η))
        (by exact i1.sub (integrable_finsetSum _ fun a _ => i2 a)) (by exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ => i3 a a'),
      integral_sub (μ := sigma2) (f := fun η => f η ^ 2) (g := fun η => ∑ a, 2 * d a * (f η * res (ph a.1 a.2) η)) i1 (by exact integrable_finsetSum _ fun a _ => i2 a), integral_finsetSum _ fun a _ => i2 a,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun a' _ => i3 a a']
    simp_rw [integral_finsetSum _ fun a' _ => i3 _ a', integral_const_mul, ph_ON', ← hb]
    congr 1
    · rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun a _ => by ring
    · exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_eq_single a (fun a' _ h => by rw [ite_eq_right h.symm, mul_zero]) (by simp), ite_eq_left rfl]; ring
  have h1 := key b
  have h2 := key c
  have e3 : ∀ η, (∑ a : WI n, c a • (fun a : WI n => res (ph a.1 a.2)) a) η = ∑ a, c a * res (ph a.1 a.2) η := fun η => by
    rw [Finset.sum_apply]; rfl
  simp_rw [e3, ← hb]
  rw [h1, h2]
  have h3 : 0 ≤ ∑ a, (c a - b a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have e4 : ∑ a, (c a - b a) ^ 2 = ∑ a, c a ^ 2 - 2 * ∑ a, c a * b a + ∑ a, b a ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
  have e5 : ∑ a, b a * b a = ∑ a, b a ^ 2 := Finset.sum_congr rfl fun a _ => by ring
  rw [e5]; linarith

theorem poly_span {n : ℕ} (P : MvPolynomial (Fin 3) ℝ) (hP : P.totalDegree ≤ n) : polyFun P ∈ Submodule.span ℝ (Set.range fun a : WI n => res (ph a.1 a.2)) := by
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℝ {f : S2 → ℝ | ∃ j ≤ n, f ∈ SHm j} ≤ _) (poly_mem_sup n P hP)
  rintro f ⟨j, hj, hf⟩
  rw [← ph_span j] at hf
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℝ (Set.range fun i => res (ph j i)) ≤ _) hf
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span ⟨⟨⟨j, by omega⟩, i⟩, rfl⟩

/-- Polynomial approximation of the kernel on small spheres. -/
theorem kk_poly {k R : ℝ} (hk : 0 ≤ k) (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : E3, R / 2 ≤ ‖w‖ → ‖w‖ ≤ R → ∀ r : ℝ, 0 ≤ r → r ≤ R / 100 → ∀ n : ℕ,
    ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ n ∧ ∀ η : S2, |kk k w (r • (η : E3)) - polyFun P η| ≤ C * (1 / 4) ^ (n + 1) := by
  obtain ⟨C, hC, H⟩ := tl_poly (k := k) (R := R) hk hR
  refine ⟨C, hC, fun w h1 h2 r hr0 hr n => ?_⟩
  obtain ⟨c, hc⟩ := H (‖w‖ ^ 2) (by nlinarith) (by gcongr) (n + 1)
  obtain ⟨L, hL⟩ : ∃ L : MvPolynomial (Fin 3) ℝ, L = MvPolynomial.C (r ^ 2) - ∑ i, MvPolynomial.C (2 * r * w i) * MvPolynomial.X i := ⟨_, rfl⟩
  have hLd : L.totalDegree ≤ 1 := by
    rw [hL]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by rw [MvPolynomial.totalDegree_C]; norm_num) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  refine ⟨∑ m ∈ Finset.range (n + 1), MvPolynomial.C (c m) * L ^ m, ?_, fun η => ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have := Finset.mem_range.mp hm
    calc m * L.totalDegree ≤ m * 1 := Nat.mul_le_mul_left _ hLd
      _ ≤ n := by omega
  · obtain ⟨x, hx⟩ : ∃ x, x = r ^ 2 - 2 * r * inner ℝ w (η : E3) := ⟨_, rfl⟩
    have hη : ‖(η : E3)‖ = 1 := norm_S2 η
    have hLe : MvPolynomial.eval (fun i => (η : E3) i) L = x := by
      rw [hL, hx, map_sub, map_sum]
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      congr 1
      rw [PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    have hin : |inner ℝ w (η : E3)| ≤ ‖w‖ := by have := abs_real_inner_le_norm w (η : E3); rwa [hη, mul_one] at this
    have hxb : |x| ≤ ‖w‖ ^ 2 / 8 := by
      rw [hx]
      have a1 : |r ^ 2 - 2 * r * inner ℝ w (η : E3)| ≤ r ^ 2 + 2 * r * ‖w‖ := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg (by positivity : 0 ≤ 2 * r)]; gcongr
      have a2 : r ≤ ‖w‖ / 50 := by linarith
      have a3 : r ^ 2 ≤ (‖w‖ / 50) ^ 2 := by gcongr
      have a4 : 2 * r * ‖w‖ ≤ 2 * (‖w‖ / 50) * ‖w‖ := by gcongr
      nlinarith [sq_nonneg ‖w‖]
    have hdist : dist w (r • (η : E3)) = Real.sqrt (‖w‖ ^ 2 + x) := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (w - r • (η : E3))), norm_sub_sq_real, norm_smul, hη, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right, hx]
      congr 1; ring
    have h3 := hc x hxb
    rw [kk, hdist, polyFun, map_sum]
    simp only [map_mul, map_pow, MvPolynomial.eval_C, hLe]
    exact h3

theorem Kre_swap {k : ℝ} (hk : 0 < k) (l : ℕ) {p : E3 → ℝ} (hp : SH l p) {w : E3} {r : ℝ} (hr : 0 < r) (hw : r < ‖w‖) :
    ∫ η : S2, kk k w (r • (η : E3)) * res p η ∂sigma2 = -(k * sby l (k * ‖w‖)) * (sbj l (k * r) * p (‖w‖⁻¹ • w)) := by
  have hw0 : 0 < ‖w‖ := hr.trans hw
  obtain ⟨ω, hω⟩ : ∃ ω : S2, (ω : E3) = ‖w‖⁻¹ • w := ⟨⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']⟩, rfl⟩
  have hwω : w = ‖w‖ • (ω : E3) := by erw [hω, smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]
  have h1 := Kre_layer hk l hp (w := r • (ω : E3)) (ρ := ‖w‖) (by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr]; exact hw)
  have h2 : ∀ η : S2, Kre k (‖w‖ • (η : E3), r • (ω : E3)) * (res p η : ℂ) = ((kk k w (r • (η : E3)) * res p η : ℝ) : ℂ) := by
    intro η
    have h3 : Kre k (‖w‖ • (η : E3), r • (ω : E3)) = (kk k w (r • (η : E3)) : ℂ) := by
      have h4 : ‖‖w‖ • (η : E3) - r • (ω : E3)‖ = dist w (r • (η : E3)) := by
        rw [dist_eq_norm]
        conv_rhs => rw [hwω]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_sub_sq_real, norm_sub_sq_real]
        simp only [norm_smul, norm_S2, real_inner_smul_left, real_inner_smul_right, real_inner_comm (ω : E3) (η : E3)]
        try ring
      rw [Kre, kk, ← h4]
      congr 1
      simp only [PhiK]
      rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
    rw [h3]; push_cast; rfl
  simp_rw [h2] at h1
  rw [integral_complex_ofReal] at h1
  have h5 := Complex.ofReal_injective h1
  rw [h5, wav_polar k l p hr ω, res, hω]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.tl_poly
#print axioms PaperVerify.IM8.proj_min
#print axioms PaperVerify.IM8.kk_poly
#print axioms PaperVerify.IM8.Kre_swap
