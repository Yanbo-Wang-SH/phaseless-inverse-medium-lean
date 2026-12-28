import PaperVerify.IM8TaylorRem
import PaperVerify.IM8Cubature
import PaperVerify.IM8PatchMulti
import PaperVerify.IM8Box

/-!
# th:sample, Step 1: finite-dimensional approximation of bounded holomorphic functions and positive quadrature

Interpolation at the `N`-th roots of unity on a circle replaces the Taylor polynomials of the paper:
* `ell_exact`: exact for polynomials of degree `< N`; `interp1`: one-dimensional error `≤ 4Λ4^{−N}`;
* **`interpN`**: `n`-dimensional tensor interpolation with error `≤ 4(2^n−1)Λ4^{−N}`; the basis functions
  `Πᵢℓ_{κᵢ}(xᵢ)` do not depend on the function approximated;
* `holo_lip2`: Lipschitz bound for bounded holomorphic functions;
* **`cub_holo`**: positive quadrature with `≤ 2N⁴+1` nodes and error `≤ 120Λ4^{−N}` for all such functions.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology NNReal

namespace PaperVerify.IM8

/-- The nodes `ρω^k`. -/
noncomputable def nd (ρ : ℝ) (N : ℕ) (k : Fin N) : ℂ := ρ * Complex.exp (2 * π * Complex.I / N) ^ (k : ℕ)

noncomputable def ell (ρ : ℝ) (N : ℕ) (k : Fin N) (x : ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, (x * (nd ρ N k)⁻¹) ^ j

theorem om_nm (N : ℕ) : ‖Complex.exp (2 * π * Complex.I / N)‖ = 1 := by
  have : (2 * π * Complex.I / N : ℂ) = ((2 * π / N : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem nd_norm {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (k : Fin N) : ‖nd ρ N k‖ = ρ := by
  unfold nd
  rw [norm_mul, norm_pow, om_nm, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]

theorem ell_exact {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (x : ℂ) {i : ℕ} (hi : i < N) :
    ∑ k, ell ρ N k x * nd ρ N k ^ i = x ^ i := by
  have hN : N ≠ 0 := by omega
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  set ω := Complex.exp (2 * π * Complex.I / N)
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have horth : ∀ j < N, ∑ k : Fin N, (ω⁻¹ ^ (k : ℕ)) ^ j * (ω ^ (k : ℕ)) ^ i = if j = i then (N : ℂ) else 0 := by
    intro j hj
    have e : ∀ k : Fin N, (ω⁻¹ ^ (k : ℕ)) ^ j * (ω ^ (k : ℕ)) ^ i = (ω⁻¹ ^ j * ω ^ i) ^ (k : ℕ) := fun k => by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (k : ℕ) j, mul_comm (k : ℕ) i]
    simp_rw [e]
    rw [Fin.sum_univ_eq_sum_range (fun k => (ω⁻¹ ^ j * ω ^ i) ^ k) N]
    split_ifs with h
    · subst h
      have : ω⁻¹ ^ j * ω ^ j = 1 := by rw [← mul_pow, inv_mul_cancel₀ hω0, one_pow]
      rw [this]; simp only [one_pow]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · have hz : ω⁻¹ ^ j * ω ^ i ≠ 1 := by
        intro h1
        rw [inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ hω0)] at h1
        exact h (hω.pow_inj hj hi h1)
      have hp : (ω⁻¹ ^ j * ω ^ i) ^ N = 1 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm i, pow_mul, pow_mul, inv_pow, hω.pow_eq_one]; simp
      have h2 := geom_sum_mul (ω⁻¹ ^ j * ω ^ i) N
      rw [hp, sub_self] at h2
      exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hz)
  have e1 : ∀ k : Fin N, ell ρ N k x * nd ρ N k ^ i =
      ∑ j ∈ Finset.range N, (N : ℂ)⁻¹ * (x ^ j * ((ρ : ℂ)⁻¹ ^ j * (ρ : ℂ) ^ i)) *
        ((ω⁻¹ ^ (k : ℕ)) ^ j * (ω ^ (k : ℕ)) ^ i) := by
    intro k
    unfold ell nd
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_inv, ← inv_pow]
    simp only [mul_pow]; ring
  simp_rw [e1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j hj => by rw [horth j (Finset.mem_range.mp hj)]]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range N) i, if_pos (Finset.mem_range.mpr hi)]
  rw [← mul_pow, inv_mul_cancel₀ hρc, one_pow, mul_one]
  field_simp

theorem ell_sum {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} {x : ℂ} (hx : ‖x‖ ≤ ρ / 4) : ∑ k, ‖ell ρ N k x‖ ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h : ∀ k : Fin N, ‖ell ρ N k x‖ ≤ (N : ℝ)⁻¹ * 2 := by
    intro k
    unfold ell
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hq : ‖x * (nd ρ N k)⁻¹‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_inv, nd_norm hρ, ← div_eq_mul_inv, div_le_iff₀ hρ]; linarith
    calc _ ≤ ∑ j ∈ Finset.range N, ‖(x * (nd ρ N k)⁻¹) ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j _ => by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hq.trans (by norm_num)) j
      _ ≤ 2 := sum_geometric_two_le N
  calc _ ≤ ∑ _k : Fin N, (N : ℝ)⁻¹ * 2 := Finset.sum_le_sum fun k _ => h k
    _ = 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

theorem interp1 {ρ Λ : ℝ} (hρ : 0 < ρ) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 (5 * ρ)))
    (hb : ∀ z ∈ ball (0 : ℂ) (5 * ρ), ‖g z‖ ≤ Λ) (N : ℕ) {x : ℂ} (hx : ‖x‖ ≤ ρ / 4) :
    ‖g x - ∑ k, ell ρ N k x * g (nd ρ N k)‖ ≤ 4 * Λ * (1 / 4) ^ N := by
  set R : ℝ≥0 := ⟨4 * ρ, by positivity⟩
  have hRe : (R : ℝ) = 4 * ρ := rfl
  have hR : 0 < R := by rw [← NNReal.coe_pos, hRe]; positivity
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 (5 * ρ) := closedBall_subset_ball (by rw [hRe]; linarith)
  have hd : DiffContOnCl ℂ g (ball 0 R) := by
    refine ⟨hg.mono (ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball (0 : ℂ) (by rw [hRe]; positivity)]
    exact hg.continuousOn.mono hsub
  have hrem : ∀ t : ℂ, ‖t‖ ≤ ρ → ‖g t - ∑ n ∈ Finset.range N, cauchyPowerSeries g 0 R n (fun _ => t)‖ ≤
      Λ * (1 / 4) ^ N * (4 / 3) := by
    intro t ht
    have h := taylor_rem hR hd (fun z hz => hb z (hsub (sphere_subset_closedBall hz))) hρ.le
      (by rw [hRe]; linarith) N ht
    refine h.trans (le_of_eq ?_)
    have : ρ / (R : ℝ) = 1 / 4 := by rw [hRe]; field_simp
    rw [this]; ring
  set P : ℂ → ℂ := fun t => ∑ n ∈ Finset.range N, cauchyPowerSeries g 0 R n (fun _ => t)
  have hP : ∀ t, P t = ∑ n ∈ Finset.range N, (cauchyPowerSeries g 0 R).coeff n * t ^ n := fun t => by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  have hPe : ∑ k, ell ρ N k x * P (nd ρ N k) = P x := by
    simp_rw [hP, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← ell_exact hρ x (Finset.mem_range.mp hn), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e : g x - ∑ k, ell ρ N k x * g (nd ρ N k) =
      (g x - P x) - ∑ k, ell ρ N k x * (g (nd ρ N k) - P (nd ρ N k)) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hPe]; ring
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hb 0 (mem_ball_self (by positivity)))
  set E := Λ * (1 / 4) ^ N * (4 / 3)
  have hE : 0 ≤ E := by positivity
  rw [e]
  calc _ ≤ ‖g x - P x‖ + ‖∑ k, ell ρ N k x * (g (nd ρ N k) - P (nd ρ N k))‖ := norm_sub_le _ _
    _ ≤ E + ∑ k, ‖ell ρ N k x‖ * E := by
        refine add_le_add (hrem x (by linarith)) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hrem _ (nd_norm hρ N k).le) (norm_nonneg _)
    _ ≤ E + 2 * E := by
        rw [← Finset.sum_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ell_sum hρ hx) hE)
    _ = _ := by simp only [E]; ring

/-- **Tensor interpolation**. -/
theorem interpN {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) : ∀ (n : ℕ) (Λ : ℝ), 0 ≤ Λ → ∀ F : (Fin n → ℂ) → ℂ,
    DifferentiableOn ℂ F (ball 0 (5 * ρ)) → (∀ z ∈ ball (0 : Fin n → ℂ) (5 * ρ), ‖F z‖ ≤ Λ) →
    ∀ x : Fin n → ℂ, ‖x‖ ≤ ρ / 4 →
      ‖F x - ∑ κ : Fin n → Fin N, (∏ i, ell ρ N (κ i) (x i)) * F (fun i => nd ρ N (κ i))‖ ≤
        4 * (2 ^ n - 1) * Λ * (1 / 4) ^ N := by
  intro n
  induction n with
  | zero =>
    intro Λ hΛ F _ _ x _
    have e : ∀ y : Fin 0 → ℂ, F y = F x := fun y => congrArg F (Subsingleton.elim _ _)
    simp [e]
  | succ n ih =>
    intro Λ hΛ F hF hb x hx
    have h5 : 0 < 5 * ρ := by positivity
    have hcons : ∀ (z : ℂ) (w : Fin n → ℂ), ‖z‖ < 5 * ρ → ‖w‖ < 5 * ρ →
        (Fin.cons z w : Fin (n + 1) → ℂ) ∈ ball (0 : Fin (n + 1) → ℂ) (5 * ρ) := by
      intro z w hz hw
      rw [mem_ball_zero_iff, pi_norm_lt_iff h5]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hz
      · simpa using (norm_le_pi_norm w j).trans_lt hw
    set x' : Fin n → ℂ := Fin.tail x
    have hx0 : ‖x 0‖ ≤ ρ / 4 := (norm_le_pi_norm x 0).trans hx
    have hx' : ‖x'‖ ≤ ρ / 4 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (norm_le_pi_norm x i.succ).trans hx
    have hxe : Fin.cons (x 0) x' = x := Fin.cons_self_tail x
    -- the first variable
    have dcons1 : Differentiable ℂ fun z : ℂ => (Fin.cons z x' : Fin (n + 1) → ℂ) := by
      rw [differentiable_pi]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using differentiable_id
      · simp
    have dcons2 : ∀ z : ℂ, Differentiable ℂ fun w : Fin n → ℂ => (Fin.cons z w : Fin (n + 1) → ℂ) := by
      intro z
      rw [differentiable_pi]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using differentiable_apply j
    have hx'5 : ‖x'‖ < 5 * ρ := by linarith
    have h1 := interp1 hρ (g := fun z => F (Fin.cons z x'))
      (hF.comp dcons1.differentiableOn fun z hz => hcons z x' (mem_ball_zero_iff.mp hz) hx'5)
      (fun z hz => hb _ (hcons z x' (mem_ball_zero_iff.mp hz) hx'5)) N hx0
    have hn5 : ∀ k : Fin N, ‖nd ρ N k‖ < 5 * ρ := fun k => by rw [nd_norm hρ]; linarith
    have h2 : ∀ k : Fin N, ‖F (Fin.cons (nd ρ N k) x') - ∑ κ : Fin n → Fin N,
        (∏ i, ell ρ N (κ i) (x' i)) * F (Fin.cons (nd ρ N k) fun i => nd ρ N (κ i))‖ ≤
          4 * (2 ^ n - 1) * Λ * (1 / 4) ^ N := fun k =>
      ih Λ hΛ (fun w => F (Fin.cons (nd ρ N k) w))
        (hF.comp (dcons2 _).differentiableOn fun w hw => hcons _ w (hn5 k) (mem_ball_zero_iff.mp hw))
        (fun w hw => hb _ (hcons _ w (hn5 k) (mem_ball_zero_iff.mp hw))) x' hx'
    have hsum : ∑ κ : Fin (n + 1) → Fin N, (∏ i, ell ρ N (κ i) (x i)) * F (fun i => nd ρ N (κ i)) =
        ∑ k, ell ρ N k (x 0) * ∑ κ : Fin n → Fin N, (∏ i, ell ρ N (κ i) (x' i)) *
          F (Fin.cons (nd ρ N k) fun i => nd ρ N (κ i)) := by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin N).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      have e1 : (fun i => nd ρ N ((Fin.consEquiv fun _ : Fin (n + 1) => Fin N) (k, κ) i)) =
          Fin.cons (nd ρ N k) fun i => nd ρ N (κ i) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [Fin.consEquiv]
        · simp [Fin.consEquiv]
      rw [e1, Fin.prod_univ_succ]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
      rw [mul_assoc]; rfl
    rw [hsum]
    set A : Fin N → ℂ := fun k => F (Fin.cons (nd ρ N k) x')
    set Bk : Fin N → ℂ := fun k => ∑ κ : Fin n → Fin N, (∏ i, ell ρ N (κ i) (x' i)) *
          F (Fin.cons (nd ρ N k) fun i => nd ρ N (κ i))
    have e : F x - ∑ k, ell ρ N k (x 0) * Bk k =
        (F (Fin.cons (x 0) x') - ∑ k, ell ρ N k (x 0) * A k) + ∑ k, ell ρ N k (x 0) * (A k - Bk k) := by
      rw [hxe]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; ring
    set E := 4 * (2 ^ n - 1) * Λ * (1 / 4 : ℝ) ^ N
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hE : 0 ≤ E := by
      have : (0 : ℝ) ≤ 2 ^ n - 1 := by linarith
      positivity
    rw [e]
    calc _ ≤ ‖F (Fin.cons (x 0) x') - ∑ k, ell ρ N k (x 0) * A k‖ + ‖∑ k, ell ρ N k (x 0) * (A k - Bk k)‖ :=
          norm_add_le _ _
      _ ≤ 4 * Λ * (1 / 4) ^ N + ∑ k, ‖ell ρ N k (x 0)‖ * E := by
          refine add_le_add h1 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h2 k) (norm_nonneg _)
      _ ≤ 4 * Λ * (1 / 4) ^ N + 2 * E := by
          rw [← Finset.sum_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ell_sum hρ hx0) hE)
      _ = _ := by simp only [E]; ring

theorem holo_lip2 {n : ℕ} {ρ Λ : ℝ} (hρ : 0 < ρ) {F : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 (5 * ρ))) (hb : ∀ z ∈ ball (0 : Fin n → ℂ) (5 * ρ), ‖F z‖ ≤ Λ)
    {y z : Fin n → ℂ} (hy : ‖y‖ ≤ ρ) : ‖z‖ ≤ ρ → ‖F z - F y‖ ≤ Λ / (2 * ρ) * ‖z - y‖ := by
  intro hz
  rcases eq_or_ne z y with h | h
  · subst h; simp
  have hzy : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  set R1 := 4 * ρ / ‖z - y‖
  have hin : ∀ t ∈ ball (0 : ℂ) R1, y + t • (z - y) ∈ ball (0 : Fin n → ℂ) (5 * ρ) := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    have h1 : ‖t • (z - y)‖ < 4 * ρ := by rw [norm_smul]; exact (lt_div_iff₀ hzy).mp ht
    calc _ ≤ ‖y‖ + ‖t • (z - y)‖ := norm_add_le _ _
      _ < 5 * ρ := by linarith
  have hd : DifferentiableOn ℂ (fun t : ℂ => F (y + t • (z - y))) (ball 0 R1) :=
    hF.comp ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn hin
  have hzy2 : ‖z - y‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith)
  have h1R : (1 : ℂ) ∈ ball (0 : ℂ) R1 := by
    rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ hzy]; linarith
  have hR1 : 0 < R1 := by positivity
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * Λ) hd (fun t ht => by
    rw [mem_closedBall, dist_eq_norm]
    have a1 := hb _ (hin t ht)
    have a2 := hb _ (hin 0 (mem_ball_self hR1))
    exact (norm_sub_le _ _).trans (by linarith)) h1R
  rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one] at h2
  have e1 : y + (1 : ℂ) • (z - y) = z := by rw [one_smul]; abel
  have e0 : y + (0 : ℂ) • (z - y) = y := by rw [zero_smul, add_zero]
  simp only [e1, e0] at h2
  refine h2.trans (le_of_eq ?_)
  simp only [R1]; field_simp; ring

/-- **Positive quadrature**. -/
theorem cub_holo {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (ν : Measure (Fin 4 → ℝ)) [IsProbabilityMeasure ν]
    {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) (hKρ : ∀ u ∈ K, ‖u‖ ≤ ρ / 4) (hKν : ∀ᵐ x ∂ν, x ∈ K) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → Fin 4 → ℝ) (w : ι → ℝ),
      Fintype.card ι ≤ 2 * N ^ 4 + 1 ∧ (∀ i, z i ∈ K) ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ (Λ : ℝ) (F : (Fin 4 → ℂ) → ℂ) (h : (Fin 4 → ℝ) → ℝ), DifferentiableOn ℂ F (ball 0 (5 * ρ)) →
        (∀ z ∈ ball (0 : Fin 4 → ℂ) (5 * ρ), ‖F z‖ ≤ Λ) → (∀ u ∈ K, ((h u : ℝ) : ℂ) = F (cpx u)) →
        AEStronglyMeasurable h ν →
        ∫ u, h u ∂ν ≤ ∑ i, w i * h (z i) + 120 * Λ * (1 / 4) ^ N := by
  classical
  set I := (Fin 4 → Fin N) × Bool
  set Φ : (Fin 4 → Fin N) → (Fin 4 → ℝ) → ℂ := fun κ u => ∏ i, ell ρ N (κ i) ((u i : ℝ) : ℂ)
  have hΦc : ∀ κ, Continuous (Φ κ) := fun κ => by
    simp only [Φ]
    refine continuous_finsetProd _ fun i _ => ?_
    unfold ell; fun_prop
  set φ0 : I → (Fin 4 → ℝ) → ℝ := fun p u => ((bif p.2 then 1 else -Complex.I) * Φ p.1 u).re
  have hφ0 : ∀ p, Continuous (φ0 p) := fun p => by
    exact Complex.continuous_re.comp (continuous_const.mul (hΦc p.1))
  have hbdd : ∀ f : (Fin 4 → ℝ) → ℝ, Continuous f → Integrable f ν := fun f hf => by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact (integrable_const B).mono' hf.aestronglyMeasurable (hKν.mono fun u hu => hB u hu)
  set eI := (Fintype.equivFin I).symm
  have hcard : Fintype.card I = 2 * N ^ 4 := by simp [I, mul_comm]
  obtain ⟨ι, hι, z, w, c1, c2, c3, c4, c5⟩ := pos_cubature ν hK hKν (M := Fintype.card I)
    (fun k => φ0 (eI k)) (fun k => hφ0 _) fun k => hbdd _ (hφ0 _)
  refine ⟨ι, hι, z, w, by rw [← hcard]; exact c1, c2, c3, c4, fun Λ F h hF hb hh hhm => ?_⟩
  have c5' : ∀ p : I, ∑ i, w i * φ0 p (z i) = ∫ x, φ0 p x ∂ν := fun p => by
    have := c5 (eI.symm p); rwa [Equiv.apply_symm_apply] at this
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hb 0 (mem_ball_self (by positivity)))
  set E := 60 * Λ * (1 / 4 : ℝ) ^ N
  set cF : (Fin 4 → Fin N) → ℂ := fun κ => F fun i => nd ρ N (κ i)
  -- the approximating function
  set P : (Fin 4 → ℝ) → ℝ := fun u => ∑ κ, ((cF κ).re * φ0 (κ, true) u - (cF κ).im * φ0 (κ, false) u)
  have hP : ∀ u, P u = (∑ κ, Φ κ u * cF κ).re := fun u => by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have e1 : φ0 (κ, true) u = (Φ κ u).re := by simp [φ0]
    have e2 : φ0 (κ, false) u = (Φ κ u).im := by simp [φ0]
    rw [e1, e2, Complex.mul_re]; ring
  have herr : ∀ u ∈ K, |h u - P u| ≤ E := by
    intro u hu
    have h1 := interpN hρ N 4 Λ hΛ F hF hb (cpx u) (by rw [cpx_norm]; exact hKρ u hu)
    have h2 : h u - P u = (F (cpx u) - ∑ κ : Fin 4 → Fin N, (∏ i, ell ρ N (κ i) (cpx u i)) * F fun i => nd ρ N (κ i)).re := by
      rw [Complex.sub_re, ← hh u hu, Complex.ofReal_re, hP]; rfl
    rw [h2]
    refine (Complex.abs_re_le_norm _).trans (h1.trans (le_of_eq ?_))
    simp only [E]; norm_num
  have hPc : Continuous P := continuous_finsetSum _ fun κ _ =>
    ((continuous_const.mul (hφ0 (κ, true))).sub (continuous_const.mul (hφ0 (κ, false))))
  have hPi := hbdd P hPc
  have hhi : Integrable h ν := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hPc.continuousOn
    refine (integrable_const (B + E)).mono' hhm (hKν.mono fun u hu => ?_)
    have a1 := herr u hu
    have a2 := hB u hu
    rw [Real.norm_eq_abs] at a2 ⊢
    have a3 : |h u| ≤ |h u - P u| + |P u| := by simpa using abs_add_le (h u - P u) (P u)
    linarith
  have hPex : ∫ u, P u ∂ν = ∑ i, w i * P (z i) := by
    simp only [P]
    have j1 : ∀ κ, Integrable (fun u => (cF κ).re * φ0 (κ, true) u) ν := fun κ => (hbdd _ (hφ0 (κ, true))).const_mul _
    have j2 : ∀ κ, Integrable (fun u => (cF κ).im * φ0 (κ, false) u) ν := fun κ => (hbdd _ (hφ0 (κ, false))).const_mul _
    have j3 : ∀ κ, Integrable (fun u => (cF κ).re * φ0 (κ, true) u - (cF κ).im * φ0 (κ, false) u) ν := fun κ =>
      (j1 κ).sub (j2 κ)
    rw [integral_finsetSum _ fun κ _ => j3 κ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [integral_sub (j1 κ) (j2 κ), integral_const_mul,
      integral_const_mul, ← c5', ← c5', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∫ u, h u ∂ν ≤ ∫ u, (P u + E) ∂ν := integral_mono_ae hhi (hPi.add (integrable_const E))
    (hKν.mono fun u hu => by have := (abs_le.mp (herr u hu)).2; show h u ≤ P u + E; linarith)
  rw [integral_add hPi (integrable_const E), integral_const, probReal_univ, one_smul, hPex] at h3
  have h4 : ∑ i, w i * P (z i) ≤ ∑ i, w i * (h (z i) + E) := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (by have := (abs_le.mp (herr _ (c2 i))).1; linarith) (c3 i).le
  have h5 : ∑ i, w i * (h (z i) + E) = ∑ i, w i * h (z i) + E := by
    simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, c4, one_mul]
  have h6 : E + E = 120 * Λ * (1 / 4) ^ N := by simp only [E]; ring
  linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.interpN
#print axioms PaperVerify.IM8.holo_lip2
#print axioms PaperVerify.IM8.cub_holo
