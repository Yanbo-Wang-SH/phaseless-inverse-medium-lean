import Mathlib

/-!
# Analytic core of lem:rotation

In the proof of lem:rotation, `D_N` is holomorphic on the strip `|Im α| < b'`, bounded by `Λ` and `2π`-periodic,
and `D_N(α + π/N) = −D_N(α)` (from (eq:rot) and `q⁺∘O_{π/N} = q⁻`). Then the Fourier coefficients
`d_j` are nonzero only for `j = (2m+1)N` ((eq:modes)), and a contour shift gives `|d_j| ≤ Λ e^{−b|j|}`, so
`|D_N(0)| ≤ 2Λ e^{−bN}/(1 − e^{−2bN}) ≤ (2Λ/(1 − e^{−2b})) e^{−bN}`.

The paper has `4Λ₀`, where `Λ₀` bounds `W` and `2Λ₀` bounds `D_N`; this agrees with `2Λ` here.

The Fourier series uses Mathlib's `AddCircle (2π)`; the contour shift uses Cauchy's theorem on a rectangle
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`), and the vertical sides cancel by periodicity.
-/

open Complex MeasureTheory intervalIntegral Set
open scoped Real

namespace PaperVerify.IM8

local instance factTwoPi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The strip `|Im z| < b`. -/
def hstrip (b : ℝ) : Set ℂ := {z | |z.im| < b}

lemma ofReal_mem_hstrip {b : ℝ} (hb : 0 < b) (x : ℝ) : (x : ℂ) ∈ hstrip b := by
  show |((x : ℂ)).im| < b
  simpa using hb

lemma add_real_mem_hstrip {b : ℝ} {z : ℂ} (hz : z ∈ hstrip b) (c : ℝ) : z + c ∈ hstrip b := by
  show |(z + c).im| < b
  have : |z.im| < b := hz
  simpa using this

lemma shift_mem_hstrip {b v : ℝ} (hv : |v| < b) (x : ℝ) : (x : ℂ) + v * I ∈ hstrip b := by
  show |((x : ℂ) + v * I).im| < b
  simpa using hv

/-- Contour shift: for a periodic holomorphic function, the integral over a period on the real axis equals the
integral on `Im = v`. -/
lemma contour_shift {G : ℂ → ℂ} {b' : ℝ} (hG : DifferentiableOn ℂ G (hstrip b'))
    (hper : ∀ z ∈ hstrip b', G (z + 2 * π) = G z) {v : ℝ} (hv : |v| < b') :
    ∫ x : ℝ in (0 : ℝ)..2 * π, G x = ∫ x : ℝ in (0 : ℝ)..2 * π, G (x + v * I) := by
  have hv' := abs_lt.1 hv
  have hrect : DifferentiableOn ℂ G (Set.uIcc (⟨0, v⟩ : ℂ).re (⟨2 * π, 0⟩ : ℂ).re ×ℂ
      Set.uIcc (⟨0, v⟩ : ℂ).im (⟨2 * π, 0⟩ : ℂ).im) := by
    refine hG.mono fun p hp => ?_
    have h2 : p.im ∈ Set.uIcc v (0 : ℝ) := hp.2
    show |p.im| < b'
    rw [Set.mem_uIcc] at h2
    rw [abs_lt]
    rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have key : (∫ x : ℝ in (0 : ℝ)..2 * π, G (x + v * I)) -
      (∫ x : ℝ in (0 : ℝ)..2 * π, G (x + ((0 : ℝ) : ℂ) * I)) +
      I • (∫ y : ℝ in v..0, G (((2 * π : ℝ) : ℂ) + y * I)) -
      I • (∫ y : ℝ in v..0, G (((0 : ℝ) : ℂ) + y * I)) = 0 :=
    integral_boundary_rect_eq_zero_of_differentiableOn G ⟨0, v⟩ ⟨2 * π, 0⟩ hrect
  have hvert : (∫ y : ℝ in v..0, G (((2 * π : ℝ) : ℂ) + y * I)) =
      ∫ y : ℝ in v..0, G (((0 : ℝ) : ℂ) + y * I) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy' : |y| < b' := by
      rw [Set.mem_uIcc] at hy
      rw [abs_lt]
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmem : ((0 : ℝ) : ℂ) + y * I ∈ hstrip b' := by
      show |(((0 : ℝ) : ℂ) + y * I).im| < b'
      simpa using hy'
    have := hper _ hmem
    rw [← this]
    congr 1
    push_cast; ring
  rw [hvert] at key
  have h0 : (fun x : ℝ => G (x + ((0 : ℝ) : ℂ) * I)) = fun x : ℝ => G x := by
    funext x; simp
  rw [h0] at key
  linear_combination -key

/-- `‖exp(−i n (x + iv))‖ = e^{nv}`. -/
lemma norm_exp_shift (n : ℤ) (x v : ℝ) :
    ‖Complex.exp (-I * n * ((x : ℂ) + v * I))‖ = Real.exp (n * v) := by
  have h : -I * (n : ℂ) * ((x : ℂ) + v * I) = ((n * v : ℝ) : ℂ) + ((-(n * x) : ℝ) : ℂ) * I := by
    push_cast
    linear_combination (-(n : ℂ) * v) * Complex.I_sq
  rw [h, Complex.norm_exp]
  simp

section Lift

/-- Lift of a `2π`-periodic continuous function to `AddCircle (2π)`. -/
noncomputable def liftPer (d : ℝ → ℂ) (h02 : d 0 = d (0 + 2 * π)) (hc : Continuous d) :
    C(AddCircle (2 * π), ℂ) :=
  ⟨AddCircle.liftIco (2 * π) 0 d, AddCircle.liftIco_continuous h02 hc.continuousOn⟩

lemma liftPer_apply {d : ℝ → ℂ} (h02 : d 0 = d (0 + 2 * π)) (hc : Continuous d) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) : liftPer d h02 hc (x : AddCircle (2 * π)) = d x := by
  show AddCircle.liftIco (2 * π) 0 d (x : AddCircle (2 * π)) = d x
  by_cases hx2 : x < 2 * π
  · exact AddCircle.liftIco_coe_apply ⟨hx.1, by rwa [zero_add]⟩
  · have hx2' : x = 2 * π := le_antisymm hx.2 (not_lt.1 hx2)
    subst hx2'
    have e : ((2 * π : ℝ) : AddCircle (2 * π)) = ((0 : ℝ) : AddCircle (2 * π)) := by
      rw [AddCircle.coe_period]; simp
    rw [e, AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith [Real.pi_pos]⟩, h02, zero_add]

lemma fourier_neg_coe (n : ℤ) (x : ℝ) :
    @AddCircle.fourier (2 * π) (-n) (x : AddCircle (2 * π)) = Complex.exp (-I * n * x) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  try ring

lemma coeff_eq {d : ℝ → ℂ} (h02 : d 0 = d (0 + 2 * π)) (hc : Continuous d) (n : ℤ) :
    AddCircle.fourierCoeff (liftPer d h02 hc) n =
      ((1 / (2 * π) : ℝ) : ℂ) * ∫ x : ℝ in (0 : ℝ)..2 * π, Complex.exp (-I * n * x) * d x := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, zero_add, Complex.real_smul]
  refine congrArg (fun t => ((1 / (2 * π) : ℝ) : ℂ) * t) ?_
  refine intervalIntegral.integral_congr fun x hx => ?_
  have hx' : x ∈ Icc (0 : ℝ) (2 * π) := by
    rw [Set.uIcc_of_le Real.two_pi_pos.le] at hx; exact hx
  show @AddCircle.fourier (2 * π) (-n) (x : AddCircle (2 * π)) • liftPer d h02 hc x =
    Complex.exp (-I * n * x) * d x
  rw [fourier_neg_coe, liftPer_apply h02 hc hx', smul_eq_mul]

end Lift

/-- Bound for the coefficients (contour shift). -/
lemma coeff_bound {D : ℂ → ℂ} {b b' Λ : ℝ} (hb : 0 < b) (hbb : b < b')
    (hD : DifferentiableOn ℂ D (hstrip b')) (hΛ : ∀ z ∈ hstrip b', ‖D z‖ ≤ Λ)
    (hper : ∀ z ∈ hstrip b', D (z + 2 * π) = D z) (n : ℤ) :
    ‖((1 / (2 * π) : ℝ) : ℂ) * ∫ x : ℝ in (0 : ℝ)..2 * π, Complex.exp (-I * n * x) * D x‖ ≤
      Λ * Real.exp (-b * |(n : ℝ)|) := by
  set G : ℂ → ℂ := fun z => Complex.exp (-I * n * z) * D z with hG
  have hGd : DifferentiableOn ℂ G (hstrip b') := by
    have h1 : Differentiable ℂ (fun z : ℂ => Complex.exp (-I * n * z)) := by fun_prop
    exact h1.differentiableOn.mul hD
  have hGper : ∀ z ∈ hstrip b', G (z + 2 * π) = G z := by
    intro z hz
    simp only [hG]
    have e : -I * (n : ℂ) * (z + 2 * π) = -I * n * z + ((-n : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hper z hz]
  have hshift : ∀ v : ℝ, |v| < b' →
      ‖((1 / (2 * π) : ℝ) : ℂ) * ∫ x : ℝ in (0 : ℝ)..2 * π, G x‖ ≤ Λ * Real.exp (n * v) := by
    intro v hv
    rw [contour_shift hGd hGper hv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have hI : ‖∫ x : ℝ in (0 : ℝ)..2 * π, G ((x : ℂ) + v * I)‖ ≤
        Λ * Real.exp (n * v) * |2 * π - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
      simp only [hG]
      rw [norm_mul, norm_exp_shift, mul_comm Λ]
      exact mul_le_mul_of_nonneg_left (hΛ _ (shift_mem_hstrip hv x)) (Real.exp_pos _).le
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hI
    calc 1 / (2 * π) * ‖∫ x : ℝ in (0 : ℝ)..2 * π, G ((x : ℂ) + v * I)‖
        ≤ 1 / (2 * π) * (Λ * Real.exp (n * v) * (2 * π)) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = Λ * Real.exp (n * v) := by field_simp
  rcases le_or_gt 0 n with hn | hn
  · have := hshift (-b) (by rw [abs_neg, abs_of_pos hb]; exact hbb)
    have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonneg hn']
    convert this using 3; ring
  · have := hshift b (by rw [abs_of_pos hb]; exact hbb)
    have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
    rw [abs_of_neg hn']
    convert this using 3; ring

/-- Antiperiodic ⇒ only the coefficients at `(2m+1)N` can be nonzero. -/
lemma coeff_vanish {D : ℂ → ℂ} {b' : ℝ} {N : ℕ} (hN : 1 ≤ N) (hb'0 : 0 < b')
    (hper : ∀ z ∈ hstrip b', D (z + 2 * π) = D z)
    (hanti : ∀ z ∈ hstrip b', D (z + ((π / N : ℝ) : ℂ)) = -D z) (n : ℤ)
    (hn : ∀ m : ℤ, n ≠ (2 * m + 1) * N) :
    ∫ x : ℝ in (0 : ℝ)..2 * π, Complex.exp (-I * n * x) * D x = 0 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set c : ℝ := π / N with hc
  set ω : ℂ := Complex.exp (-I * n * c) with hω
  set g : ℝ → ℂ := fun x => Complex.exp (-I * n * x) * D x with hg
  have hgshift : ∀ x : ℝ, g (x + c) = -ω * g x := by
    intro x
    simp only [hg, hω]
    have h1 := hanti (x : ℂ) (ofReal_mem_hstrip hb'0 x)
    push_cast
    rw [h1]
    have : -I * (n : ℂ) * ((x : ℂ) + (c : ℂ)) = -I * n * x + -I * n * c := by ring
    rw [this, Complex.exp_add]
    ring
  have hperR : Function.Periodic g (2 * π) := by
    intro x
    simp only [hg]
    have := hper (x : ℂ) (ofReal_mem_hstrip hb'0 x)
    push_cast
    rw [this]
    have e : -I * (n : ℂ) * ((x : ℂ) + 2 * π) = -I * n * x + ((-n : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  set Iv := ∫ x : ℝ in (0 : ℝ)..2 * π, g x with hIv
  have hshift : Iv = -ω * Iv := by
    have h1 : (∫ x : ℝ in (0 : ℝ)..2 * π, g (x + c)) = Iv := by
      rw [intervalIntegral.integral_comp_add_right g c, zero_add,
        add_comm (2 * π) c, hperR.intervalIntegral_add_eq c 0, zero_add]
    have h2 : (∫ x : ℝ in (0 : ℝ)..2 * π, g (x + c)) = -ω * Iv := by
      rw [hIv, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => hgshift x
    exact h1.symm.trans h2
  have hω1 : ω ≠ -1 := by
    intro hω1
    have hθ : -I * (n : ℂ) * c = ((-(n * c) : ℝ) : ℂ) * I := by push_cast; ring
    have hre : Real.cos (-(n * c)) = -1 := by
      have := congrArg Complex.re hω1
      rw [hω, hθ, Complex.exp_ofReal_mul_I_re] at this
      simpa using this
    have hcos : Real.cos (-(n * c) - π) = 1 := by rw [Real.cos_sub_pi, hre]; ring
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hcos
    apply hn (-k - 1)
    have hr : (n : ℝ) = (2 * (-(k : ℝ) - 1) + 1) * N := by
      have e1 : (n : ℝ) * c * N = n * π := by rw [hc]; field_simp
      have h3 : (k : ℝ) * (2 * π) * N = (-(n * c) - π) * N := by rw [hk]
      have e2 : π * (2 * k * N + n + N) = 0 := by linear_combination h3 - e1
      have e3 : 2 * (k : ℝ) * N + n + N = 0 :=
        (mul_eq_zero.1 e2).resolve_left Real.pi_ne_zero
      linarith
    exact_mod_cast hr
  have h : (1 + ω) * Iv = 0 := by linear_combination hshift
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (by linear_combination h) hω1
  · exact h

/-- Sum of the two-sided geometric series. -/
lemma odd_sum {Λ b : ℝ} {N : ℕ} (hN : 1 ≤ N) (hb : 0 < b) :
    HasSum (fun m : ℤ => Λ * Real.exp (-b * |((((2 * m + 1) * N : ℤ)) : ℝ)|))
      (2 * Λ * Real.exp (-(b * N)) / (1 - Real.exp (-(2 * b * N)))) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set r : ℝ := Real.exp (-(2 * b * N)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  set S : ℝ := Λ * Real.exp (-(b * N)) * (1 - r)⁻¹ with hS
  have hhalf : HasSum (fun k : ℕ => Λ * Real.exp (-b * ((2 * k + 1) * N))) S := by
    have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Λ * Real.exp (-(b * N)))
    refine this.congr_fun fun k => ?_
    simp only [hr]
    rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hall : HasSum (fun m : ℤ => Λ * Real.exp (-b * |((((2 * m + 1) * N : ℤ)) : ℝ)|))
      (S + S) := by
    refine HasSum.of_nat_of_neg_add_one ?_ ?_
    · refine hhalf.congr_fun fun k => ?_
      push_cast
      rw [abs_of_nonneg (by positivity)]
    · refine hhalf.congr_fun fun k => ?_
      push_cast
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hN0.le)]
      congr 2; ring
  convert hall using 1
  rw [hS]; field_simp; ring

/-- **Analytic core of lem:rotation**. -/
theorem rotation_core {D : ℂ → ℂ} {b b' Λ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hb : 0 < b)
    (hbb : b < b') (hD : DifferentiableOn ℂ D (hstrip b'))
    (hΛ : ∀ z ∈ hstrip b', ‖D z‖ ≤ Λ)
    (hper : ∀ z ∈ hstrip b', D (z + 2 * π) = D z)
    (hanti : ∀ z ∈ hstrip b', D (z + ((π / N : ℝ) : ℂ)) = -D z) :
    ‖D 0‖ ≤ 2 * Λ / (1 - Real.exp (-(2 * b))) * Real.exp (-(b * N)) := by
  have hb'0 : 0 < b' := hb.trans hbb
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0 (by simpa using ofReal_mem_hstrip hb'0 0))
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set d : ℝ → ℂ := fun x => D x with hd
  have hdc : Continuous d :=
    hD.continuousOn.comp_continuous continuous_ofReal fun x => ofReal_mem_hstrip hb'0 x
  have hd02 : d 0 = d (0 + 2 * π) := by
    simp only [hd]
    have := hper 0 (by simpa using ofReal_mem_hstrip hb'0 0)
    push_cast
    rw [zero_add] at this ⊢
    exact this.symm
  set F := liftPer d hd02 hdc with hF
  set c : ℤ → ℂ := AddCircle.fourierCoeff F with hc
  have hcoef : ∀ n, c n = ((1 / (2 * π) : ℝ) : ℂ) *
      ∫ x : ℝ in (0 : ℝ)..2 * π, Complex.exp (-I * n * x) * D x := fun n => coeff_eq hd02 hdc n
  have hbound : ∀ n : ℤ, ‖c n‖ ≤ Λ * Real.exp (-b * |(n : ℝ)|) := fun n => by
    rw [hcoef]; exact coeff_bound hb hbb hD hΛ hper n
  have hvan : ∀ n : ℤ, (∀ m : ℤ, n ≠ (2 * m + 1) * N) → c n = 0 := fun n hn => by
    rw [hcoef, coeff_vanish hN hb'0 hper hanti n hn, mul_zero]
  -- summability
  have hgsum : Summable fun n : ℤ => Λ * Real.exp (-b * |(n : ℝ)|) := by
    have hr0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
    have hr1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    refine Summable.of_nat_of_neg_add_one ?_ ?_
    · refine ((summable_geometric_of_lt_one hr0 hr1).mul_left Λ).congr fun k => ?_
      push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg k), ← Real.exp_natCast_mul]
      congr 2; ring
    · refine ((summable_geometric_of_lt_one hr0 hr1).mul_left (Λ * Real.exp (-b))).congr
        fun k => ?_
      push_cast
      rw [abs_of_neg (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)] : -((k : ℝ) + 1) < 0),
        ← Real.exp_natCast_mul,
        mul_assoc, ← Real.exp_add]
      congr 2; ring
  have hcsum : Summable c := Summable.of_norm_bounded hgsum hbound
  have hnsum : Summable fun n => ‖c n‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hgsum
  have hsum := AddCircle.hasSum_fourier_series_apply_of_summable hcsum 0
  simp only [AddCircle.fourier_eval_zero, smul_eq_mul, mul_one] at hsum
  have hF0 : F 0 = D 0 := by
    have e : ((0 : ℝ) : AddCircle (2 * π)) = 0 := by simp
    rw [← e, hF, liftPer_apply hd02 hdc ⟨le_rfl, Real.two_pi_pos.le⟩]
    simp [hd]
  rw [hF0] at hsum
  -- reindexing
  set e : ℤ → ℤ := fun m => (2 * m + 1) * N with he
  have heinj : Function.Injective e := by
    intro m1 m2 h
    simp only [he] at h
    have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hN)
    have := mul_right_cancel₀ hN' h
    linarith
  have hsupp : Function.support (fun n => ‖c n‖) ⊆ Set.range e := by
    intro n hn
    by_contra hcon
    apply hn
    show ‖c n‖ = 0
    rw [hvan n fun m hm => hcon ⟨m, hm.symm⟩, norm_zero]
  have hre : ∑' n, ‖c n‖ = ∑' m, ‖c (e m)‖ := (heinj.tsum_eq hsupp).symm
  have hall := odd_sum (Λ := Λ) hN hb
  have hle : ∑' m, ‖c (e m)‖ ≤ 2 * Λ * Real.exp (-(b * N)) / (1 - Real.exp (-(2 * b * N))) := by
    rw [← hall.tsum_eq]
    exact Summable.tsum_le_tsum (fun m => hbound (e m)) (hnsum.comp_injective heinj)
      hall.summable
  have hfin : ‖D 0‖ ≤ 2 * Λ * Real.exp (-(b * N)) / (1 - Real.exp (-(2 * b * N))) := by
    rw [← hsum.tsum_eq]
    exact (norm_tsum_le_tsum_norm hnsum).trans (hre ▸ hle)
  have hr2 : Real.exp (-(2 * b * N)) ≤ Real.exp (-(2 * b)) :=
    Real.exp_le_exp.2 (by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
  have hd0 : 0 < 1 - Real.exp (-(2 * b)) := by
    have := Real.exp_lt_one_iff.2 (show -(2 * b) < 0 by linarith); linarith
  calc ‖D 0‖ ≤ 2 * Λ * Real.exp (-(b * N)) / (1 - Real.exp (-(2 * b * N))) := hfin
    _ ≤ 2 * Λ * Real.exp (-(b * N)) / (1 - Real.exp (-(2 * b))) :=
        div_le_div₀ (by positivity) le_rfl hd0 (by linarith)
    _ = 2 * Λ / (1 - Real.exp (-(2 * b))) * Real.exp (-(b * N)) := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.contour_shift
#print axioms PaperVerify.IM8.rotation_core
