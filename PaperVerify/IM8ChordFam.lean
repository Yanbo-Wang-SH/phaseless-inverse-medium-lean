import PaperVerify.IM8SurfDens
import PaperVerify.IM8ChordQ

/-!
# th:phase, step 1: complex extension of the signed chord length, uniform in `(p,v)`

`f_{p,v}(u) = χ(p+uv)`, `Q = D·D`, `σ(u) = u Q(u)^{1/2}`. **`chord_fam`**: there are `h, ρ, m, B > 0` such that
for all `‖p‖ < h`, `‖v‖ = 1` (sup norm on `ℝ²`), `σ` is holomorphic on `|u| < ρ`, `|σ(u)| ≤ B|u|`, and
for real `u`, `σ(u) = u·t` with `t ≥ m` and `|u|t = |φ(p+uv) − φ(p)|`.
-/

open MeasureTheory Metric Set Filter
open scoped Topology NNReal

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem cpx_line {n : ℕ} (p v : Fin n → ℝ) (t : ℝ) : cpx (p + t • v) = cpx p + (t : ℂ) • cpx v := by
  funext i; simp [cpx]

/-- Real-valued on the real axis ⇒ the derivative at 0 is real. -/
theorem deriv_im_zero {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g 0) (h : ∀ᶠ t : ℝ in 𝓝 0, (g t).im = 0) :
    (deriv g 0).im = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => g t) (deriv g 0) 0 := by
    have := hg.hasDerivAt
    rw [← Complex.ofReal_zero] at this
    exact this.comp_ofReal
  have h2 : HasDerivAt (fun t : ℝ => (g t).im) (deriv g 0).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => (g t).im) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h
  exact h2.unique h3

theorem sum_sq_ge {a : Fin 3 → ℂ} (hr : ∀ i, (a i).im = 0) {μ : ℝ} (hμ : 0 < μ) (h : μ ≤ ‖a‖) :
    μ ^ 2 ≤ ∑ i, (a i).re ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, μ ≤ ‖a i‖ := by
    by_contra hc
    push_neg at hc
    exact absurd ((pi_norm_lt_iff hμ).mpr hc) (not_lt.mpr h)
  have e : ‖a i‖ ^ 2 = (a i).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr i]; ring
  calc μ ^ 2 ≤ ‖a i‖ ^ 2 := pow_le_pow_left₀ hμ.le hi 2
    _ = (a i).re ^ 2 := e
    _ ≤ _ := Finset.single_le_sum (f := fun j => (a j).re ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

theorem sq_sum_real {a : Fin 3 → ℂ} (hr : ∀ i, (a i).im = 0) :
    ∑ i, a i * a i = ((∑ i, (a i).re ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have : a i = ((a i).re : ℂ) := Complex.ext rfl (by simp [hr i])
  rw [this]; simp; ring

theorem chord_fam {Γ : Set R3} {p0 : R3} (c : SurfChart Γ p0) :
    ∃ h ρ m B : ℝ, 0 < h ∧ 0 < ρ ∧ h + ρ ≤ c.r ∧ 0 < m ∧ 0 < B ∧
      ∀ p v : Fin 2 → ℝ, ‖p‖ < h → ‖v‖ = 1 → ∃ σ : ℂ → ℂ,
        DifferentiableOn ℂ σ (ball 0 ρ) ∧ (∀ u ∈ ball (0 : ℂ) ρ, ‖σ u‖ ≤ B * ‖u‖) ∧
        ∀ u : ℝ, |u| < ρ → ∃ t : ℝ, m ≤ t ∧ σ u = ((u * t : ℝ) : ℂ) ∧
          |u| * t = ‖c.φ (p + u • v) - c.φ p‖ := by
  obtain ⟨L0, hL0, hlip0⟩ := holo_lip c.hr c.holo
  set L := L0 + 1
  have hL : 0 < L := by positivity
  have hlip : ∀ x ∈ ball (0 : Fin 2 → ℂ) (c.r / 8), ∀ y ∈ ball (0 : Fin 2 → ℂ) (c.r / 8),
      ‖c.χ y - c.χ x‖ ≤ L * ‖y - x‖ := fun x hx y hy =>
    (hlip0 x hx y hy).trans (mul_le_mul_of_nonneg_right (by simp only [L]; linarith) (norm_nonneg _))
  have hr := c.hr
  set ρ0 := c.r / 16
  have hρ0 : 0 < ρ0 := by simp only [ρ0]; linarith
  -- `f_{p,v}`
  set f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℂ → (Fin 3 → ℂ) := fun p v z => c.χ (cpx p + z • cpx v)
  have hmem : ∀ p v : Fin 2 → ℝ, ‖p‖ < ρ0 → ‖v‖ = 1 → ∀ z ∈ ball (0 : ℂ) ρ0,
      cpx p + z • cpx v ∈ ball (0 : Fin 2 → ℂ) (c.r / 8) := by
    intro p v hp hv z hz
    rw [mem_ball_zero_iff] at hz ⊢
    have h1 := norm_add_le (cpx p) (z • cpx v)
    rw [norm_smul, cpx_norm, cpx_norm, hv, mul_one] at h1
    simp only [ρ0] at hp hz; linarith
  have hfd : ∀ p v : Fin 2 → ℝ, ‖p‖ < ρ0 → ‖v‖ = 1 → DifferentiableOn ℂ (f p v) (ball 0 ρ0) := by
    intro p v hp hv
    have hl : Differentiable ℂ fun z : ℂ => cpx p + z • cpx v :=
      (differentiable_const _).add (differentiable_id.smul_const _)
    exact c.holo.comp hl.differentiableOn fun z hz =>
      ball_subset_ball (by linarith) (hmem p v hp hv z hz)
  have hfl : ∀ p v : Fin 2 → ℝ, ‖p‖ < ρ0 → ‖v‖ = 1 → ∀ z ∈ ball (0 : ℂ) ρ0, ∀ w ∈ ball (0 : ℂ) ρ0,
      ‖f p v z - f p v w‖ ≤ L * ‖z - w‖ := by
    intro p v hp hv z hz w hw
    refine (hlip _ (hmem p v hp hv w hw) _ (hmem p v hp hv z hz)).trans (le_of_eq ?_)
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, cpx_norm, hv, mul_one]
  have hf1 : ∀ p v : Fin 2 → ℝ, ‖p‖ < ρ0 → ‖v‖ = 1 → ∀ z ∈ ball (0 : ℂ) ρ0,
      ‖deriv (f p v) z‖ ≤ L := by
    intro p v hp hv z hz
    refine norm_deriv_le_of_lipschitzOn (C := ⟨L, hL.le⟩) (isOpen_ball.mem_nhds hz) ?_
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [dist_eq_norm, dist_eq_norm]; exact hfl p v hp hv a ha b hb
  set L2 := 2 * L / ρ0
  have hL2 : 0 < L2 := by positivity
  have hf2 : ∀ p v : Fin 2 → ℝ, ‖p‖ < ρ0 → ‖v‖ = 1 → ∀ z ∈ ball (0 : ℂ) ρ0,
      ‖deriv (f p v) z - deriv (f p v) 0‖ ≤ L2 * ‖z‖ := by
    intro p v hp hv z hz
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hdd : DifferentiableOn ℂ (fun z => deriv (f p v) z i) (ball 0 ρ0) :=
      differentiableOn_pi.mp ((hfd p v hp hv).deriv isOpen_ball) i
    have hb := dslope_bound hρ0 hdd
      (fun w hw => (norm_le_pi_norm (deriv (f p v) w) i).trans (hf1 p v hp hv w hw)) z hz
    have e := sub_smul_dslope (fun z => deriv (f p v) z i) 0 z
    rw [sub_zero] at e
    rw [Pi.sub_apply, ← e, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  -- lower bound for the derivative at 0
  have hd0 : ∀ v : Fin 2 → ℝ, ‖v‖ = 1 → deriv (f 0 v) 0 = fderiv ℂ c.χ 0 (cpx v) := by
    intro v _
    have e0 : cpx (0 : Fin 2 → ℝ) = 0 := by funext i; simp [cpx]
    have h1 : HasDerivAt (fun z : ℂ => cpx (0 : Fin 2 → ℝ) + z • cpx v) (cpx v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (cpx v)).const_add (cpx (0 : Fin 2 → ℝ))
    have h2 : HasFDerivAt c.χ (fderiv ℂ c.χ 0) (cpx (0 : Fin 2 → ℝ) + (0 : ℂ) • cpx v) := by
      rw [e0, zero_smul, add_zero]
      exact (c.holo.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasFDerivAt
    exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv
  obtain ⟨μ, hμ, hμl⟩ : ∃ μ > 0, ∀ v : Fin 2 → ℝ, ‖v‖ = 1 → μ ≤ ‖deriv (f 0 v) 0‖ := by
    have hS : IsCompact (sphere (0 : Fin 2 → ℝ) 1) := isCompact_sphere _ _
    have hne : (sphere (0 : Fin 2 → ℝ) 1).Nonempty := ⟨fun _ => 1, by
      rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]⟩
    have hcont : ContinuousOn (fun v : Fin 2 → ℝ => ‖fderiv ℂ c.χ 0 (cpx v)‖) (sphere 0 1) :=
      ((fderiv ℂ c.χ 0).continuous.comp cpx_cont).norm.continuousOn
    obtain ⟨v0, hv0, hmin⟩ := hS.exists_isMinOn hne hcont
    refine ⟨_, norm_pos_iff.mpr (c.imm v0 fun h => ?_), fun v hv => ?_⟩
    · rw [h, mem_sphere_zero_iff_norm, norm_zero] at hv0; exact zero_ne_one hv0
    · rw [hd0 v hv]; exact hmin (mem_sphere_zero_iff_norm.mpr hv)
  set h := min ρ0 (μ * ρ0 / (4 * L)) 
  have hh : 0 < h := lt_min hρ0 (by positivity)
  have hlow : ∀ p v : Fin 2 → ℝ, ‖p‖ < h → ‖v‖ = 1 → μ / 2 ≤ ‖deriv (f p v) 0‖ := by
    intro p v hp hv
    have hp0 : ‖p‖ < ρ0 := hp.trans_le (min_le_left _ _)
    have h00 : ‖(0 : Fin 2 → ℝ)‖ < ρ0 := by rw [norm_zero]; exact hρ0
    have m0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ0 := mem_ball_self hρ0
    have hsub : ball (0 : ℂ) (ρ0 / 2) ⊆ ball 0 ρ0 := ball_subset_ball (by linarith)
    have hd1 := hfd p v hp0 hv
    have hd2 := hfd 0 v h00 hv
    have hcb : closedBall (0 : ℂ) (ρ0 / 2) ⊆ ball 0 ρ0 := closedBall_subset_ball (by linarith)
    have hdc : DiffContOnCl ℂ (fun z => f p v z - f 0 v z) (ball 0 (ρ0 / 2)) :=
      ((hd1.sub hd2).mono hcb).diffContOnCl_ball le_rfl
    have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < ρ0 / 2) hdc
      (C := L * ‖p‖) fun z hz => by
        have hz' : z ∈ ball (0 : ℂ) ρ0 := hcb (sphere_subset_closedBall hz)
        refine (hlip _ (hmem 0 v h00 hv z hz') _ (hmem p v hp0 hv z hz')).trans (le_of_eq ?_)
        have e0 : cpx (0 : Fin 2 → ℝ) = 0 := by funext i; simp [cpx]
        rw [add_sub_add_right_eq_sub, e0, sub_zero, cpx_norm]
    have e : deriv (fun z => f p v z - f 0 v z) 0 = deriv (f p v) 0 - deriv (f 0 v) 0 :=
      deriv_fun_sub (hd1.differentiableAt (isOpen_ball.mem_nhds m0))
        (hd2.differentiableAt (isOpen_ball.mem_nhds m0))
    rw [e] at hC
    have hple : ‖p‖ ≤ μ * ρ0 / (4 * L) := hp.le.trans (min_le_right _ _)
    have h1 : L * ‖p‖ / (ρ0 / 2) ≤ μ / 2 := by
      rw [div_le_iff₀ (by linarith)]
      rw [le_div_iff₀ (by positivity)] at hple
      nlinarith
    have h2 := hμl v hv
    have h3 := norm_sub_norm_le (deriv (f 0 v) 0) (deriv (f p v) 0)
    rw [norm_sub_rev] at h3
    linarith
  set qm := (μ / 2) ^ 2
  have hqm : 0 < qm := by positivity
  set A := 6 * L2 * (2 * L + L2)
  have hA : 0 < A := by positivity
  set ρ := min ρ0 (min 1 (qm / A))
  have hρ : 0 < ρ := lt_min hρ0 (lt_min one_pos (by positivity))
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρA : ρ * A ≤ qm := by
    rw [← le_div_iff₀ hA]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h, ρ, Real.sqrt (qm / 2), 3 * L, hh, hρ, ?_, Real.sqrt_pos.mpr (by positivity), by positivity,
    fun p v hp hv => ?_⟩
  · have a1 : h ≤ ρ0 := min_le_left _ _
    have a2 : ρ ≤ ρ0 := min_le_left _ _
    simp only [ρ0] at a1 a2; linarith
  have hp0 : ‖p‖ < ρ0 := hp.trans_le (min_le_left _ _)
  have hreal : ∀ t : ℝ, |t| < ρ0 → f p v t = embC (c.φ (p + t • v)) := by
    intro t ht
    have h1 : p + t • v ∈ ball (0 : Fin 2 → ℝ) c.r := by
      rw [mem_ball_zero_iff]
      have := norm_add_le p (t • v)
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs] at this
      simp only [ρ0] at hp0 ht; linarith
    show c.χ (cpx p + (t : ℂ) • cpx v) = _
    rw [← cpx_line, c.real _ h1]
  have hfd' := hfd p v hp0 hv
  have hda : DifferentiableAt ℂ (f p v) 0 :=
    hfd'.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hρ0))
  have him0 : ∀ i, (deriv (f p v) 0 i).im = 0 := by
    intro i
    have e : deriv (f p v) 0 i = deriv (fun z => f p v z i) 0 :=
      (congrFun (deriv_pi fun j => differentiableAt_pi.mp hda j) i)
    rw [e]
    refine deriv_im_zero (differentiableAt_pi.mp hda i) ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) hρ0] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    rw [hreal t ht]; exact Complex.ofReal_im _
  set q0 := ∑ i, (deriv (f p v) 0 i).re ^ 2
  have hq0 : qm ≤ q0 := sum_sq_ge him0 (by positivity) (hlow p v hp hv)
  have hq0p : 0 < q0 := hqm.trans_le hq0
  have hq0L : q0 ≤ 3 * L ^ 2 := by
    calc q0 ≤ ∑ _i : Fin 3, L ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 := (Complex.abs_re_le_norm (deriv (f p v) 0 i)).trans
            ((norm_le_pi_norm _ i).trans (hf1 p v hp0 hv 0 (mem_ball_self hρ0)))
          exact sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2
      _ = 3 * L ^ 2 := by simp
  set Q : ℂ → ℂ := fun z => ∑ i, dslope (f p v) 0 z i * dslope (f p v) 0 z i
  have hcs : ∀ u : ℂ, ‖u‖ < ρ → ‖Q u - q0‖ ≤ q0 / 2 ∧ f p v u - f p v 0 = u • dslope (f p v) 0 u ∧
      DifferentiableAt ℂ (fun z => z * Q z ^ ((2 : ℂ)⁻¹)) u ∧
      (u * Q u ^ ((2 : ℂ)⁻¹)) ^ 2 = u ^ 2 * Q u := by
    intro u hu
    refine chord_sigma hρ0 hfd' (fun z hz => hf2 p v hp0 hv z hz)
      (hf1 p v hp0 hv 0 (mem_ball_self hρ0)) hq0p (sq_sum_real him0) (hu.trans_le (min_le_left _ _)) ?_
    have hu1 : ‖u‖ ≤ 1 := hu.le.trans hρ1
    have h1 : L2 * ‖u‖ ≤ L2 := mul_le_of_le_one_right hL2.le hu1
    have h2 : L2 * ‖u‖ * (2 * L + L2 * ‖u‖) ≤ L2 * ‖u‖ * (2 * L + L2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : ‖u‖ * A ≤ qm := (mul_le_mul_of_nonneg_right hu.le hA.le).trans hρA
    simp only [A] at h3
    push_cast
    nlinarith
  refine ⟨fun z => z * Q z ^ ((2 : ℂ)⁻¹), fun u hu =>
    (hcs u (mem_ball_zero_iff.mp hu)).2.2.1.differentiableWithinAt, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨h1, -, -, h4⟩ := hcs u (mem_ball_zero_iff.mp hu)
    have h5 : ‖Q u‖ ≤ 9 * L ^ 2 := by
      have := norm_add_le (Q u - q0) (q0 : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0p] at this
      nlinarith
    show ‖u * Q u ^ ((2 : ℂ)⁻¹)‖ ≤ 3 * L * ‖u‖
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← norm_pow, h4, norm_mul, norm_pow]
    calc ‖u‖ ^ 2 * ‖Q u‖ ≤ ‖u‖ ^ 2 * (9 * L ^ 2) := mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _ = _ := by ring
  · have hu' : ‖(u : ℂ)‖ < ρ := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have huρ0 : |u| < ρ0 := hu.trans_le (min_le_left _ _)
    obtain ⟨h1, h2, -, -⟩ := hcs u hu'
    have h00 : f p v 0 = embC (c.φ p) := by
      have := hreal 0 (by rw [abs_zero]; exact hρ0)
      simpa using this
    -- `D(u)` is a real vector
    have him : ∀ i, (dslope (f p v) 0 (u : ℂ) i).im = 0 := by
      intro i
      by_cases hu0 : u = 0
      · subst hu0
        rw [Complex.ofReal_zero, dslope_same]; exact him0 i
      · have e := congrFun h2 i
        rw [hreal u huρ0, h00, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at e
        have e2 := congrArg Complex.im e
        rw [Complex.im_ofReal_mul] at e2
        have e3 : (embC (c.φ (p + u • v)) i - embC (c.φ p) i).im = 0 := by simp [embC]
        rw [e3] at e2
        exact (mul_eq_zero.mp e2.symm).resolve_left hu0
    set q := ∑ i, (dslope (f p v) 0 (u : ℂ) i).re ^ 2
    have hQq : Q u = (q : ℂ) := sq_sum_real him
    have hqge : qm / 2 ≤ q := by
      rw [hQq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
      linarith [(abs_le.mp h1).1]
    have hqp : 0 < q := by linarith
    refine ⟨Real.sqrt q, Real.sqrt_le_sqrt hqge, (chord_real hqp hQq).1, ?_⟩
    have hcomp : ∀ i, c.φ (p + u • v) i - c.φ p i = u * (dslope (f p v) 0 (u : ℂ) i).re := by
      intro i
      have e := congrFun h2 i
      rw [hreal u huρ0, h00, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at e
      have e2 := congrArg Complex.re e
      rw [Complex.re_ofReal_mul] at e2
      rw [← e2]; simp [embC]
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg u)]
    congr 1
    simp only [q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    show _ = (c.φ (p + u • v) i - c.φ p i) ^ 2
    rw [hcomp i]; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.chord_fam
