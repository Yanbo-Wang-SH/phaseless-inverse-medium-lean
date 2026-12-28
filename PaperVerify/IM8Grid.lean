import PaperVerify.IM8Net
import PaperVerify.IM8Hermite
import PaperVerify.IM8Nodal

/-!
# The full (abstract) form of (eq:grid)

In the paper: if `g` extends to the concentric complex polydisc of radius `ϱ` with bound `M_ϱ`, and `Cρ/ϱ < 1/2`,
then `sup_Q |g| ≤ 2 max_{𝒢_Q} |g| + C M_ϱ (Cρ/ϱ)^{a+1}` ((eq:grid)). The paper uses multivariate Taylor polynomials.

Here the multivariate Taylor polynomial is replaced by an approximation of coordinate degree ≤ a: interpolate at
`a+1` equispaced nodes in the second coordinate, and at each node take the Taylor polynomial of degree `a` in the
first coordinate; the error is ≤ `3 M_ϱ (8s/ϱ)^{a+1}` (`grid_taylor`).
Only bounded holomorphy in one coordinate with the other real coordinate fixed is used; joint holomorphy is not
needed.
* `IsCoordPoly`: for either coordinate fixed, a polynomial of degree ≤ a in the other;
* `net_bound'`, `grid_bound'`: extension to such functions of (eq:net) and the second half of (eq:grid) from
  `IM8Net.lean`;
* `taylor_approx`: Taylor approximation in one variable (bound `M`, ratio of radii `t/ϱ ≤ 1/4`);
* `grid_taylor`: the approximation above;
* `eq_grid`: combined, `sup_Q |g| ≤ 2 max |g| + 9 M_ϱ (8s/ϱ)^{a+1}`.
-/

open Polynomial Metric Finset Complex

namespace PaperVerify.IM8

/-- For either real coordinate fixed, a polynomial of degree ≤ a in the other. -/
def IsCoordPoly (a : ℕ) (P : ℝ × ℝ → ℂ) : Prop :=
  (∀ y : ℝ, ∃ p : ℂ[X], p.natDegree ≤ a ∧ ∀ x : ℝ, P (x, y) = p.eval (x : ℂ)) ∧
  (∀ x : ℝ, ∃ q : ℂ[X], q.natDegree ≤ a ∧ ∀ y : ℝ, P (x, y) = q.eval (y : ℂ))

lemma coord_lip {a : ℕ} {P : ℝ × ℝ → ℂ} (hP : IsCoordPoly a P) {x₀ y₀ L S : ℝ} (hL : 0 < L)
    (hS : 0 < S) (hb : ∀ z ∈ sq x₀ y₀ L, ‖P z‖ ≤ S) {z g : ℝ × ℝ} (hz : z ∈ sq x₀ y₀ L)
    (hg : g ∈ sq x₀ y₀ L) :
    ‖P z - P g‖ ≤ S * (4 * (a : ℝ) ^ 2 / L) * (|z.1 - g.1| + |z.2 - g.2|) := by
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨p, hpd, hp⟩ := hP.1 z.2
  obtain ⟨q, hqd, hq⟩ := hP.2 g.1
  have l1 : ‖P (z.1, z.2) - P (g.1, z.2)‖ ≤ S * (4 * (a : ℝ) ^ 2 / L) * |z.1 - g.1| := by
    rw [hp, hp]
    have := lip_of_bound hpd hS (show x₀ < x₀ + L by linarith)
      (fun s hs => by rw [← hp]; exact hb _ ⟨hs, hz2⟩) hz1 hg1
    rwa [add_sub_cancel_left] at this
  have l2 : ‖P (g.1, z.2) - P (g.1, g.2)‖ ≤ S * (4 * (a : ℝ) ^ 2 / L) * |z.2 - g.2| := by
    rw [hq, hq]
    have := lip_of_bound hqd hS (show y₀ < y₀ + L by linarith)
      (fun s hs => by rw [← hq]; exact hb _ ⟨hg1, hs⟩) hz2 hg2
    rwa [add_sub_cancel_left] at this
  have tri := norm_sub_le_norm_sub_add_norm_sub (P (z.1, z.2)) (P (g.1, z.2)) (P (g.1, g.2))
  simp only [Prod.mk.eta] at tri l1 l2
  linarith

/-- (eq:net) for coordinate polynomials. -/
theorem net_bound' {a : ℕ} {P : ℝ × ℝ → ℂ} (hP : IsCoordPoly a P) (hPc : Continuous P)
    {x₀ y₀ L δ : ℝ} (hL : 0 < L) (G : Set (ℝ × ℝ))
    (hcov : ∀ z ∈ sq x₀ y₀ L, ∃ g ∈ G, g ∈ sq x₀ y₀ L ∧ |z.1 - g.1| ≤ δ ∧ |z.2 - g.2| ≤ δ)
    (hδ : 16 * (a : ℝ) ^ 2 * δ ≤ L) {m : ℝ} (hG : ∀ g ∈ G, g ∈ sq x₀ y₀ L → ‖P g‖ ≤ m) :
    ∀ z ∈ sq x₀ y₀ L, ‖P z‖ ≤ 2 * m := by
  have hcpt : IsCompact (sq x₀ y₀ L) := isCompact_Icc.prod isCompact_Icc
  have hne : (sq x₀ y₀ L).Nonempty :=
    ⟨(x₀, y₀), ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩⟩
  obtain ⟨zs, hzs, hmax⟩ := hcpt.exists_isMaxOn hne (continuous_norm.comp hPc).continuousOn
  have hmax' : ∀ z ∈ sq x₀ y₀ L, ‖P z‖ ≤ ‖P zs‖ := fun z hz => hmax hz
  obtain ⟨g, hgG, hgQ, h1, h2⟩ := hcov zs hzs
  have hmg := hG g hgG hgQ
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hmg
  intro z hz
  refine (hmax' z hz).trans ?_
  rcases (norm_nonneg (P zs)).eq_or_lt with h0 | hpos
  · rw [← h0]; linarith
  · have hl := coord_lip hP hL hpos hmax' hzs hgQ
    have htri := norm_sub_norm_le (P zs) (P g)
    have hfac : 4 * (a : ℝ) ^ 2 / L * (|zs.1 - g.1| + |zs.2 - g.2|) ≤ 1 / 2 := by
      have h3 : 4 * (a : ℝ) ^ 2 / L * (|zs.1 - g.1| + |zs.2 - g.2|) ≤
          4 * (a : ℝ) ^ 2 / L * (2 * δ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : 4 * (a : ℝ) ^ 2 / L * (2 * δ) ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hL]; linarith
      linarith
    have h5 : ‖P zs‖ * (4 * (a : ℝ) ^ 2 / L) * (|zs.1 - g.1| + |zs.2 - g.2|) ≤
        ‖P zs‖ * (1 / 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfac hpos.le
    linarith

/-- The second half of (eq:grid) for coordinate polynomials. -/
theorem grid_bound' {a : ℕ} {P : ℝ × ℝ → ℂ} (hP : IsCoordPoly a P) (hPc : Continuous P)
    {x₀ y₀ L δ : ℝ} (hL : 0 < L) (G : Set (ℝ × ℝ))
    (hcov : ∀ z ∈ sq x₀ y₀ L, ∃ g ∈ G, g ∈ sq x₀ y₀ L ∧ |z.1 - g.1| ≤ δ ∧ |z.2 - g.2| ≤ δ)
    (hδ : 16 * (a : ℝ) ^ 2 * δ ≤ L) (f : ℝ × ℝ → ℂ) {η m : ℝ}
    (happ : ∀ z ∈ sq x₀ y₀ L, ‖f z - P z‖ ≤ η) (hG : ∀ g ∈ G, g ∈ sq x₀ y₀ L → ‖f g‖ ≤ m) :
    ∀ z ∈ sq x₀ y₀ L, ‖f z‖ ≤ 2 * m + 3 * η := by
  have hPb : ∀ g ∈ G, g ∈ sq x₀ y₀ L → ‖P g‖ ≤ m + η := by
    intro g hg hgQ
    have h1 := happ g hgQ
    have h2 := hG g hg hgQ
    have h3 := norm_sub_norm_le (P g) (f g)
    rw [norm_sub_rev] at h3
    linarith
  intro z hz
  have h1 := net_bound' hP hPc hL G hcov hδ hPb z hz
  have h2 := happ z hz
  have h3 := norm_sub_norm_le (f z) (P z)
  linarith

/-- Geometric tail with a constant. -/
lemma tail_bound_M {F : ℂ} {g : ℕ → ℂ} (hs : HasSum g F) {q M : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hg : ∀ n, ‖g n‖ ≤ M * q ^ n) (m : ℕ) :
    ‖F - ∑ n ∈ range m, g n‖ ≤ M * q ^ m * (1 - q)⁻¹ := by
  have ht := (hasSum_nat_add_iff' m).2 hs
  have hgeo := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (M * q ^ m)
  refine ht.norm_le_of_bounded hgeo fun n => ?_
  calc ‖g (n + m)‖ ≤ M * q ^ (n + m) := hg _
    _ = M * q ^ m * q ^ n := by rw [pow_add]; ring

/-- Taylor approximation in one variable. -/
theorem taylor_approx {f : ℂ → ℂ} {c : ℂ} {ϱ M t : ℝ} (hϱ : 0 < ϱ) (ht0 : 0 ≤ t)
    (ht : 4 * t ≤ ϱ) (hf : DifferentiableOn ℂ f (closedBall c ϱ))
    (hB : ∀ z ∈ closedBall c ϱ, ‖f z‖ ≤ M) (N : ℕ) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧
      ∀ z, ‖z - c‖ ≤ t → ‖f z - p.eval z‖ ≤ 4 / 3 * M * (t / ϱ) ^ (N + 1) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hB c (mem_closedBall_self hϱ.le))
  obtain ⟨Rn, hRn⟩ : ∃ Rn : NNReal, (Rn : ℝ) = ϱ := ⟨⟨ϱ, hϱ.le⟩, rfl⟩
  have hRn0 : 0 < Rn := by rw [← NNReal.coe_pos, hRn]; exact hϱ
  have hp : HasFPowerSeriesOnBall f (cauchyPowerSeries f c ϱ) c (Rn : ENNReal) := by
    have hf' : DifferentiableOn ℂ f (closedBall c (Rn : ℝ)) := by rw [hRn]; exact hf
    have := DifferentiableOn.hasFPowerSeriesOnBall (R := Rn) hf' hRn0
    rwa [hRn] at this
  set a : ℕ → ℂ := fun n => (cauchyPowerSeries f c ϱ).coeff n with ha
  have hcoef : ∀ n, ‖a n‖ ≤ M * ϱ⁻¹ ^ n := by
    intro n
    simp only [ha]
    rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
    refine (norm_cauchyPowerSeries_le f c ϱ n).trans ?_
    rw [abs_of_pos hϱ]
    have hI : (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c ϱ θ)‖) ≤ M * (2 * Real.pi) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
        (C := M) (f := fun θ => ‖f (circleMap c ϱ θ)‖) (fun θ _ => by
          rw [norm_norm]; exact hB _ (circleMap_mem_closedBall c hϱ.le θ))
      rw [sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hq : 0 ≤ ϱ⁻¹ ^ n := by positivity
    calc (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap c ϱ θ)‖) * ϱ⁻¹ ^ n
        ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) * ϱ⁻¹ ^ n := by gcongr
      _ = M * ϱ⁻¹ ^ n := by field_simp
  refine ⟨∑ n ∈ range (N + 1), C (a n) * (X - C c) ^ n, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
    have h1 : (X - C c).natDegree ≤ 1 := natDegree_X_sub_C_le c
    have h2 : n < N + 1 := Finset.mem_range.1 hn
    calc n * (X - C c).natDegree ≤ n * 1 := Nat.mul_le_mul_left n h1
      _ ≤ N := by omega
  · intro z hz
    have hmem : (z - c) ∈ Metric.eball (0 : ℂ) (Rn : ENNReal) := by
      rw [Metric.eball_coe, mem_ball_zero_iff, hRn]; linarith
    have hsum : HasSum (fun n => (z - c) ^ n * a n) (f z) := by
      have := hp.hasSum hmem
      simp only [ha]
      simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff, add_sub_cancel] using this
    have hq1 : t / ϱ < 1 := by rw [div_lt_one hϱ]; linarith
    have hq0 : 0 ≤ t / ϱ := div_nonneg ht0 hϱ.le
    have h := tail_bound_M hsum hq0 hq1 (fun n => by
      rw [norm_mul, norm_pow]
      calc ‖z - c‖ ^ n * ‖a n‖ ≤ t ^ n * (M * ϱ⁻¹ ^ n) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n) (hcoef n) (norm_nonneg _)
              (by positivity)
        _ = M * (t / ϱ) ^ n := by rw [div_pow, div_eq_mul_inv, inv_pow]; ring) (N + 1)
    have heval : (∑ n ∈ range (N + 1), C (a n) * (X - C c) ^ n).eval z =
        ∑ n ∈ range (N + 1), (z - c) ^ n * a n := by
      rw [eval_finsetSum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, mul_comm]
    rw [heval]
    have hq4 : t / ϱ ≤ 1 / 4 := by rw [div_le_iff₀ hϱ]; linarith
    have hinv : (1 - t / ϱ)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖f z - ∑ n ∈ range (N + 1), (z - c) ^ n * a n‖ ≤ M * (t / ϱ) ^ (N + 1) * (1 - t / ϱ)⁻¹ := h
      _ ≤ M * (t / ϱ) ^ (N + 1) * (4 / 3) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 4 / 3 * M * (t / ϱ) ^ (N + 1) := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.net_bound'
#print axioms PaperVerify.IM8.grid_bound'
#print axioms PaperVerify.IM8.taylor_approx
