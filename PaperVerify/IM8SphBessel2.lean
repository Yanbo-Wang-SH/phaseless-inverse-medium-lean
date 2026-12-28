import PaperVerify.IM8SphBessel

/-!
# Two-sided bounds for `a_l(D)² = ∫₀^D j_l(κt)² t² dt` and the ratio `a_l(R)/a_l(2R)`

In the paper (DLMF 10.53.1–2), for `2kR` small and uniformly for `0 < D ≤ 2R`,
`a_l(D) ≍ k^l D^{l+3/2}/((2l+1)!!√(2l+3))`, and `a_l(R)/a_l(2R) ≤ C2^{−l−3/2}`.
Here, for `κD ≤ 1/2`,
`(9/16)Q ≤ a_l(D)² ≤ (25/16)Q`, `Q = κ^{2l}D^{2l+3}/((2l+1)!!²(2l+3))`;
hence for `κ·2R ≤ 1/2`, `a_l(R)² ≤ (25/9)·2^{−(2l+3)}·a_l(2R)²`, that is, `a_l(R)/a_l(2R) ≤ (5/3)2^{−l−3/2}`.
-/

open Set intervalIntegral Nat

namespace PaperVerify.IM8

theorem sbj_continuousOn (l : ℕ) : ContinuousOn (sbj l) (Icc (-1) 1) := by
  have hc : (0 : ℝ) < ((2 * l + 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  refine continuousOn_tsum (u := fun k => (1 / 2 : ℝ) ^ k * (1 / ((2 * l + 1)‼ : ℝ)))
    (fun k => (by unfold sbjTerm; fun_prop : Continuous (fun x => sbjTerm l x k)).continuousOn)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _) ?_
  intro k x hx
  have hx1 : |x| ≤ 1 := abs_le.mpr hx
  rw [Real.norm_eq_abs]
  refine (sbjTerm_bound l x k).trans ?_
  have h1 : x ^ 2 / 2 ≤ 1 / 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have h2 : |x| ^ l ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
  gcongr

theorem sbj_two_sided (l : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    3 / 4 * (x ^ l / ((2 * l + 1)‼ : ℝ)) ≤ sbj l x ∧ sbj l x ≤ 5 / 4 * (x ^ l / ((2 * l + 1)‼ : ℝ)) := by
  have hax : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have h := sbj_main l hax
  rw [abs_of_nonneg hx0] at h
  have hc : 0 ≤ x ^ l / ((2 * l + 1)‼ : ℝ) := by positivity
  have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have h' : x ^ 2 * (x ^ l / ((2 * l + 1)‼ : ℝ)) ≤ 1 / 4 * (x ^ l / ((2 * l + 1)‼ : ℝ)) :=
    mul_le_mul_of_nonneg_right hx2 hc
  constructor <;> linarith [abs_le.mp (h.trans h')]

/-- `a_l(D)²`. -/
noncomputable def aSq (l : ℕ) (κ D : ℝ) : ℝ := ∫ t in (0 : ℝ)..D, sbj l (κ * t) ^ 2 * t ^ 2

theorem aSq_bounds (l : ℕ) {κ D : ℝ} (hκ : 0 ≤ κ) (hD : 0 ≤ D) (hκD : κ * D ≤ 1 / 2) :
    9 / 16 * (κ ^ (2 * l) * D ^ (2 * l + 3) / (((2 * l + 1)‼ : ℝ) ^ 2 * (2 * l + 3))) ≤ aSq l κ D ∧
      aSq l κ D ≤ 25 / 16 * (κ ^ (2 * l) * D ^ (2 * l + 3) / (((2 * l + 1)‼ : ℝ) ^ 2 * (2 * l + 3))) := by
  set c := ((2 * l + 1)‼ : ℝ) with hcdef
  have hc : 0 < c := by rw [hcdef]; exact_mod_cast Nat.doubleFactorial_pos _
  -- integral of the main term
  have hmain : ∫ t in (0 : ℝ)..D, (κ * t) ^ (2 * l) / c ^ 2 * t ^ 2 =
      κ ^ (2 * l) * D ^ (2 * l + 3) / (c ^ 2 * (2 * l + 3)) := by
    have e : (fun t : ℝ => (κ * t) ^ (2 * l) / c ^ 2 * t ^ 2) =
        fun t => κ ^ (2 * l) / c ^ 2 * t ^ (2 * l + 2) := by
      funext t; rw [mul_pow, pow_add]; ring
    rw [e, intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    field_simp
    ring
  -- pointwise
  have hpt : ∀ t ∈ Icc (0 : ℝ) D,
      9 / 16 * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2) ≤ sbj l (κ * t) ^ 2 * t ^ 2 ∧
      sbj l (κ * t) ^ 2 * t ^ 2 ≤ 25 / 16 * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2) := by
    intro t ht
    have hx0 : 0 ≤ κ * t := mul_nonneg hκ ht.1
    have hx : κ * t ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left ht.2 hκ) hκD
    obtain ⟨h1, h2⟩ := sbj_two_sided l hx0 hx
    rw [← hcdef] at h1 h2
    have hb : 0 ≤ (κ * t) ^ l / c := by positivity
    have hsq1 : (3 / 4 * ((κ * t) ^ l / c)) ^ 2 ≤ sbj l (κ * t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hsq2 : sbj l (κ * t) ^ 2 ≤ (5 / 4 * ((κ * t) ^ l / c)) ^ 2 := by
      have : 0 ≤ sbj l (κ * t) := le_trans (by positivity) h1
      exact pow_le_pow_left₀ this h2 2
    have e1 : (3 / 4 * ((κ * t) ^ l / c)) ^ 2 = 9 / 16 * ((κ * t) ^ (2 * l) / c ^ 2) := by
      ring
    have e2 : (5 / 4 * ((κ * t) ^ l / c)) ^ 2 = 25 / 16 * ((κ * t) ^ (2 * l) / c ^ 2) := by
      ring
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    constructor
    · rw [e1] at hsq1
      calc 9 / 16 * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2) = 9 / 16 * ((κ * t) ^ (2 * l) / c ^ 2) * t ^ 2 := by ring
        _ ≤ sbj l (κ * t) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hsq1 ht2
    · rw [e2] at hsq2
      calc sbj l (κ * t) ^ 2 * t ^ 2 ≤ 25 / 16 * ((κ * t) ^ (2 * l) / c ^ 2) * t ^ 2 :=
            mul_le_mul_of_nonneg_right hsq2 ht2
        _ = 25 / 16 * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2) := by ring
  -- integrability
  have hcont : ContinuousOn (fun t => sbj l (κ * t) ^ 2 * t ^ 2) (uIcc 0 D) := by
    rw [uIcc_of_le hD]
    have : ContinuousOn (fun t => sbj l (κ * t)) (Icc 0 D) := by
      refine (sbj_continuousOn l).comp (continuous_const.mul continuous_id).continuousOn ?_
      intro t ht
      have hx0 : 0 ≤ κ * t := mul_nonneg hκ ht.1
      have hx : κ * t ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left ht.2 hκ) hκD
      exact ⟨by linarith, by linarith⟩
    exact (this.pow 2).mul (continuous_pow 2).continuousOn
  have hI : IntervalIntegrable (fun t => sbj l (κ * t) ^ 2 * t ^ 2) MeasureTheory.volume 0 D :=
    hcont.intervalIntegrable
  have hM : ∀ a : ℝ, IntervalIntegrable (fun t => a * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2))
      MeasureTheory.volume 0 D := fun a => (by fun_prop : Continuous fun t : ℝ =>
        a * ((κ * t) ^ (2 * l) / c ^ 2 * t ^ 2)).intervalIntegrable _ _
  constructor
  · have := integral_mono_on hD (hM (9 / 16)) hI fun t ht => (hpt t ht).1
    rw [intervalIntegral.integral_const_mul, hmain] at this
    exact this
  · have := integral_mono_on hD hI (hM (25 / 16)) fun t ht => (hpt t ht).2
    rw [intervalIntegral.integral_const_mul, hmain] at this
    exact this

end PaperVerify.IM8

#print axioms PaperVerify.IM8.aSq_bounds
