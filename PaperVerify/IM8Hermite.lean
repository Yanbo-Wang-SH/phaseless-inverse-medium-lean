import Mathlib

/-!
# The interpolation remainder at the end of lem:poles (factor of the analytic remainder)

End of the proof of lem:poles: the nodes lie in `[-a, a]`, the contour has radius `D`, and on the radius
`r' ≥ a` the analytic remainder of Lagrange interpolation is at most `M · D (D−r')^{-1} ((r'+a)/(D−a))^{m+1}`.

Here the norm form of the Hermite remainder formula is proved for arbitrary distinct nodes:
`‖f x − P x‖ ≤ D · M · A^{#s} / (ρn^{#s} · ρx)`, where on the circle `|z| = D` we have `‖f‖ ≤ M`,
`‖z − v_i‖ ≥ ρn`, `‖z − x‖ ≥ ρx`, and `‖x − v_i‖ ≤ A`. Taking `A = r'+a`, `ρn = D−a`, `ρx = D−r'`
gives the factor in the paper.

Mathlib has no general residue theorem. The proof uses the partial fraction identity
`1/(z−x) − Σ_i ℓ_i(x)/(z−v_i) = w(x)/(w(z)(z−x))` (`lagrange_partial_fraction`)
to reduce the contour integral of the remainder to several Cauchy integral formulas.
-/

open Polynomial Metric Finset
open scoped Real

namespace PaperVerify.IM8

variable {ι : Type*} [DecidableEq ι]

lemma lagrange_partial_fraction {s : Finset ι} {v : ι → ℂ} (hvs : Set.InjOn v s)
    (hs : s.Nonempty) {z x : ℂ} (hzx : z ≠ x) (hzv : ∀ i ∈ s, z ≠ v i) :
    (z - x)⁻¹ - ∑ i ∈ s, (Lagrange.basis s v i).eval x * (z - v i)⁻¹ =
      (Lagrange.nodal s v).eval x / ((Lagrange.nodal s v).eval z * (z - x)) := by
  obtain ⟨N, hN⟩ : ∃ N : ℂ[X], N = Lagrange.nodal s v := ⟨_, rfl⟩
  rw [← hN]
  have hNz : N.eval z ≠ 0 := by
    rw [hN, Lagrange.eval_nodal]
    exact Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (hzv i hi)
  have hroot : (N - C (N.eval z)).IsRoot z := by simp [IsRoot]
  have hq := (mul_divByMonic_eq_iff_isRoot (p := N - C (N.eval z)) (a := z)).2 hroot
  obtain ⟨q, hqdef⟩ : ∃ q : ℂ[X], q = (N - C (N.eval z)) /ₘ (X - C z) := ⟨_, rfl⟩
  rw [← hqdef] at hq
  have hqe : ∀ t : ℂ, (t - z) * q.eval t = N.eval t - N.eval z := by
    intro t
    have := congrArg (eval t) hq
    simpa using this
  have hcard : 0 < #s := Finset.card_pos.2 hs
  have hdeg : q.degree < #s := by
    have h1 : q.natDegree = #s - 1 := by
      rw [hqdef, natDegree_divByMonic _ (monic_X_sub_C z), natDegree_sub_C, hN,
        Lagrange.natDegree_nodal, natDegree_X_sub_C]
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [h1]
    exact_mod_cast Nat.sub_lt hcard one_pos
  have hnode : ∀ i ∈ s, q.eval (v i) = N.eval z * (z - v i)⁻¹ := by
    intro i hi
    have h := hqe (v i)
    have h0 : N.eval (v i) = 0 := by rw [hN]; exact Lagrange.eval_nodal_at_node hi
    rw [h0, zero_sub] at h
    have hne : z - v i ≠ 0 := sub_ne_zero.2 (hzv i hi)
    rw [eq_mul_inv_iff_mul_eq₀ hne]
    linear_combination -h
  have hint := Lagrange.eq_interpolate_of_eval_eq (r := fun i => N.eval z * (z - v i)⁻¹)
    hvs hdeg hnode
  have hx := hqe x
  rw [hint, Lagrange.interpolate_apply, eval_finsetSum] at hx
  simp only [eval_mul, eval_C] at hx
  have hzx' : z - x ≠ 0 := sub_ne_zero.2 hzx
  have e : ∑ i ∈ s, N.eval z * (z - v i)⁻¹ * eval x (Lagrange.basis s v i) =
      N.eval z * ∑ i ∈ s, (Lagrange.basis s v i).eval x * (z - v i)⁻¹ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at hx
  have hsum : ∑ i ∈ s, (Lagrange.basis s v i).eval x * (z - v i)⁻¹ =
      (N.eval z - N.eval x) / (N.eval z * (z - x)) := by
    rw [eq_div_iff (mul_ne_zero hNz hzx')]
    linear_combination -hx
  rw [hsum]
  field_simp
  ring

/-- **Norm estimate for the Hermite remainder** (arbitrary distinct nodes, contour `|z| = D`). -/
theorem hermite_remainder {s : Finset ι} {v : ι → ℂ} (hvs : Set.InjOn v s) (hs : s.Nonempty)
    {f : ℂ → ℂ} {D : ℝ} (hD : 0 < D) (hf : DiffContOnCl ℂ f (ball (0 : ℂ) D)) {x : ℂ}
    {M A ρn ρx : ℝ} (hρn : 0 < ρn) (hρx : 0 < ρx)
    (hM : ∀ z ∈ sphere (0 : ℂ) D, ‖f z‖ ≤ M)
    (hn : ∀ z ∈ sphere (0 : ℂ) D, ∀ i ∈ s, ρn ≤ ‖z - v i‖)
    (hxs : ∀ z ∈ sphere (0 : ℂ) D, ρx ≤ ‖z - x‖)
    (hvD : ∀ i ∈ s, ‖v i‖ < D) (hxD : ‖x‖ < D) (hA : ∀ i ∈ s, ‖x - v i‖ ≤ A) :
    ‖f x - (Lagrange.interpolate s v (fun i => f (v i))).eval x‖ ≤
      D * M * A ^ #s / (ρn ^ #s * ρx) := by
  have hcont : ContinuousOn f (sphere (0 : ℂ) D) :=
    hf.continuousOn.mono (sphere_subset_closedBall.trans (closure_ball (0 : ℂ) hD.ne').ge)
  have hzx : ∀ z ∈ sphere (0 : ℂ) D, z ≠ x := fun z hz h => by
    have := hxs z hz; rw [h, sub_self, norm_zero] at this; linarith
  have hzv : ∀ z ∈ sphere (0 : ℂ) D, ∀ i ∈ s, z ≠ v i := fun z hz i hi h => by
    have := hn z hz i hi; rw [h, sub_self, norm_zero] at this; linarith
  have hci : ∀ (w : ℂ) (b : ℂ), (∀ z ∈ sphere (0 : ℂ) D, z ≠ w) →
      ContinuousOn (fun z => (z - w)⁻¹ • (b • f z)) (sphere (0 : ℂ) D) := by
    intro w b hw
    exact (ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn
      (fun z hz => sub_ne_zero.2 (hw z hz))).smul (hcont.const_smul b)
  have hcauchy : ∀ (w : ℂ) (b : ℂ), ‖w‖ < D →
      (∮ z in C((0 : ℂ), D), (z - w)⁻¹ • (b • f z)) = (2 * π * Complex.I : ℂ) • (b • f w) :=
    fun w b hw => (hf.const_smul b).circleIntegral_sub_inv_smul (mem_ball_zero_iff.2 hw)
  -- induction: partial sums
  have key : ∀ t : Finset ι, (∀ i ∈ t, i ∈ s) →
      ContinuousOn (fun z => (z - x)⁻¹ • ((1 : ℂ) • f z) -
        ∑ i ∈ t, (z - v i)⁻¹ • ((Lagrange.basis s v i).eval x • f z)) (sphere (0 : ℂ) D) ∧
      (∮ z in C((0 : ℂ), D), ((z - x)⁻¹ • ((1 : ℂ) • f z) -
        ∑ i ∈ t, (z - v i)⁻¹ • ((Lagrange.basis s v i).eval x • f z))) =
        (2 * π * Complex.I : ℂ) • ((1 : ℂ) • f x -
          ∑ i ∈ t, (Lagrange.basis s v i).eval x • f (v i)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty, sub_zero]
      exact ⟨hci x 1 hzx, hcauchy x 1 hxD⟩
    | insert j t hj ih =>
      intro hts
      obtain ⟨hc, hI⟩ := ih fun i hi => hts i (Finset.mem_insert_of_mem hi)
      have hjs : j ∈ s := hts j (Finset.mem_insert_self j t)
      have hcj := hci (v j) ((Lagrange.basis s v j).eval x) (fun z hz => hzv z hz j hjs)
      have efun : (fun z => (z - x)⁻¹ • ((1 : ℂ) • f z) -
          ∑ i ∈ insert j t, (z - v i)⁻¹ • ((Lagrange.basis s v i).eval x • f z)) =
          fun z => ((z - x)⁻¹ • ((1 : ℂ) • f z) -
            ∑ i ∈ t, (z - v i)⁻¹ • ((Lagrange.basis s v i).eval x • f z)) -
            (z - v j)⁻¹ • ((Lagrange.basis s v j).eval x • f z) := by
        funext z
        rw [Finset.sum_insert hj]; abel
      rw [efun]
      refine ⟨hc.sub hcj, ?_⟩
      rw [circleIntegral.integral_sub (hc.circleIntegrable hD.le) (hcj.circleIntegrable hD.le),
        hI, hcauchy (v j) _ (hvD j hjs), Finset.sum_insert hj, ← smul_sub]
      congr 1; abel
  obtain ⟨-, hI⟩ := key s fun i hi => hi
  -- bound on the circle
  have hbound : ∀ z ∈ sphere (0 : ℂ) D, ‖(z - x)⁻¹ • ((1 : ℂ) • f z) -
      ∑ i ∈ s, (z - v i)⁻¹ • ((Lagrange.basis s v i).eval x • f z)‖ ≤
      A ^ #s / (ρn ^ #s * ρx) * M := by
    intro z hz
    have e : (z - x)⁻¹ • ((1 : ℂ) • f z) -
        ∑ i ∈ s, (z - v i)⁻¹ • ((Lagrange.basis s v i).eval x • f z) =
        ((z - x)⁻¹ - ∑ i ∈ s, (Lagrange.basis s v i).eval x * (z - v i)⁻¹) * f z := by
      simp only [smul_eq_mul, one_mul, sub_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, lagrange_partial_fraction hvs hs (hzx z hz) (hzv z hz), norm_mul, norm_div, norm_mul,
      Lagrange.eval_nodal, Lagrange.eval_nodal, norm_prod, norm_prod]
    have h1 : ∏ i ∈ s, ‖x - v i‖ ≤ A ^ #s := by
      rw [← Finset.prod_const]
      gcongr with i hi
      exact hA i hi
    have h2 : ρn ^ #s ≤ ∏ i ∈ s, ‖z - v i‖ := by
      rw [← Finset.prod_const]
      gcongr with i hi
      exact hn z hz i hi
    have h3 : ρn ^ #s * ρx ≤ (∏ i ∈ s, ‖z - v i‖) * ‖z - x‖ :=
      mul_le_mul h2 (hxs z hz) hρx.le ((pow_pos hρn _).le.trans h2)
    have hA0 : 0 ≤ A ^ #s := (Finset.prod_nonneg fun i _ => norm_nonneg _).trans h1
    exact mul_le_mul (div_le_div₀ hA0 h1 (mul_pos (pow_pos hρn _) hρx) h3) (hM z hz)
      (norm_nonneg _) (div_nonneg hA0 (mul_pos (pow_pos hρn _) hρx).le)
  have hnorm := circleIntegral.norm_integral_le_of_norm_le_const hD.le hbound
  rw [hI, norm_smul] at hnorm
  have h2pi : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  have eP : (1 : ℂ) • f x - ∑ i ∈ s, (Lagrange.basis s v i).eval x • f (v i) =
      f x - (Lagrange.interpolate s v (fun i => f (v i))).eval x := by
    rw [Lagrange.interpolate_apply, eval_finsetSum, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, smul_eq_mul, mul_comm]
  rw [h2pi, eP] at hnorm
  have hpi : 0 < 2 * π := Real.two_pi_pos
  have : 2 * π * ‖f x - (Lagrange.interpolate s v (fun i => f (v i))).eval x‖ ≤
      2 * π * (D * M * A ^ #s / (ρn ^ #s * ρx)) := by
    calc _ ≤ 2 * π * D * (A ^ #s / (ρn ^ #s * ρx) * M) := hnorm
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hpi

end PaperVerify.IM8

#print axioms PaperVerify.IM8.lagrange_partial_fraction
#print axioms PaperVerify.IM8.hermite_remainder
