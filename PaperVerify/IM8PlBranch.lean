import PaperVerify.IM8PlPoint
import PaperVerify.IM8PolesSqrt
import PaperVerify.IM8PlStep2
import PaperVerify.IM8Kernel

/-!
# lem:poles, Step 2: separation and extension of the two branches

`Kcx k a e t = cos(kS)/(4πS)`, `S = ((a+te)·(a+te))^{1/2}`, is holomorphic and bounded for `|t| ≤ |a|/5`
(`Kcx_diff`, `Kcx_bd`) and equals `kk` on the real axis (`Kcx_real`).
**`branch`**: the pointwise expression is `≤ σ` on `h ≤ |t| ≤ 2h` ⇒ an explicit bound for the extension of
`𝒫(w+te,w)` on `|t| ≤ rs` (the right-hand side of `poles_step2`).
-/

open Metric Set

namespace PaperVerify.IM8

noncomputable def Sqx (a e : E3) (t : ℂ) : ℂ := (∑ i, ((a i : ℂ) + t * e i) ^ 2) ^ (((1 / 2 : ℝ)) : ℂ)
noncomputable def Kcx (k : ℝ) (a e : E3) (t : ℂ) : ℂ := Complex.cos (k * Sqx a e t) / (4 * Real.pi * Sqx a e t)

theorem sq_norm3 (a : E3) : ∑ i, a i ^ 2 = ‖a‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

theorem Sqx_real (a e : E3) (t : ℝ) : Sqx a e t = (‖a + t • e‖ : ℂ) := by
  have h : ∑ i, ((a i : ℂ) + (t : ℂ) * e i) ^ 2 = ((‖a + t • e‖ ^ 2 : ℝ) : ℂ) := by
    rw [← sq_norm3]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [Sqx, h, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

theorem Kcx_real (k : ℝ) (w w' e : E3) (t : ℝ) : Kcx k (w - w') e t = (kk k (w + t • e) w' : ℂ) := by
  rw [Kcx, Sqx_real, kk, dist_eq_norm, show w + t • e - w' = w - w' + t • e by abel]
  push_cast; rfl

section
variable {a e : E3} (he : ‖e‖ = 1) (ha : a ≠ 0) {t : ℂ} (ht : ‖t‖ ≤ ‖a‖ / 5)
include he ha ht

theorem Sqx_ne : Sqx a e t ≠ 0 := by
  have h0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h := sqrt_branch_lower (fun i => a i) (fun i => e i) (by rw [sq_norm3, he]; norm_num) t
    (by rw [sq_norm3, Real.sqrt_sq h0.le]; exact ht)
  rw [sq_norm3] at h
  have h2 : 0 < Real.sqrt (‖a‖ ^ 2 / 2) := Real.sqrt_pos.mpr (by positivity)
  exact norm_pos_iff.mp (h2.trans_le h)

theorem Kcx_diff (k : ℝ) : DifferentiableAt ℂ (Kcx k a e) t := by
  have h0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h1 : DifferentiableAt ℂ (Sqx a e) t :=
    sqrt_branch_diff (fun i => a i) (fun i => e i) (by rw [sq_norm3, he]; norm_num) (by rw [sq_norm3]; positivity) t
      (by rw [sq_norm3, Real.sqrt_sq h0.le]; exact ht)
  have h2 := Sqx_ne he ha ht
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold Kcx
  exact ((h1.const_mul (k : ℂ)).ccos).div (h1.const_mul _) (mul_ne_zero (mul_ne_zero (by norm_num) hpi) h2)

theorem Sqx_le : ‖Sqx a e t‖ ≤ 2 * ‖a‖ := by
  rw [Sqx, norm_half_pow]
  have h1 : ‖∑ i, ((a i : ℂ) + t * e i) ^ 2‖ ≤ (2 * ‖a‖) ^ 2 := by
    calc _ ≤ ∑ i, (2 * a i ^ 2 + 2 * ‖t‖ ^ 2 * e i ^ 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_pow]
          have h2 : ‖(a i : ℂ) + t * e i‖ ≤ |a i| + ‖t‖ * |e i| := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, Complex.norm_real, Complex.norm_real]; rfl
          calc ‖(a i : ℂ) + t * e i‖ ^ 2 ≤ (|a i| + ‖t‖ * |e i|) ^ 2 := by gcongr
            _ ≤ 2 * |a i| ^ 2 + 2 * (‖t‖ * |e i|) ^ 2 := by nlinarith [sq_nonneg (|a i| - ‖t‖ * |e i|)]
            _ = _ := by rw [mul_pow, sq_abs, sq_abs]; ring
      _ = 2 * ‖a‖ ^ 2 + 2 * ‖t‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sq_norm3, sq_norm3, he]; ring
      _ ≤ _ := by
          have h3 : ‖t‖ ^ 2 ≤ (‖a‖ / 5) ^ 2 := by gcongr
          nlinarith [sq_nonneg ‖a‖]
  calc _ ≤ ((2 * ‖a‖) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
    _ = 2 * ‖a‖ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]

theorem Kcx_bd {k : ℝ} (hk : 0 ≤ k) : ‖Kcx k a e t‖ ≤ Real.exp (2 * k * ‖a‖) / ‖a‖ := by
  have h0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h1 := sqrt_branch_lower (fun i => a i) (fun i => e i) (by rw [sq_norm3, he]; norm_num) t
    (by rw [sq_norm3, Real.sqrt_sq h0.le]; exact ht)
  rw [sq_norm3] at h1
  have h2 : ‖a‖ / 2 ≤ ‖Sqx a e t‖ := by
    refine le_trans ?_ h1
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg ‖a‖]
  have h3 : ‖Complex.cos (k * Sqx a e t)‖ ≤ Real.exp (2 * k * ‖a‖) := by
    have h4 : ‖(k : ℂ) * Sqx a e t‖ ≤ 2 * k * ‖a‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
      have := Sqx_le he ha ht
      nlinarith
    set z := (k : ℂ) * Sqx a e t
    have h5 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one]
    have h6 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, norm_neg]
    rw [Complex.cos, norm_div]
    have h7 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h7, div_le_iff₀ (by norm_num)]
    have h8 := Real.exp_le_exp.mpr h4
    refine (norm_add_le _ _).trans ?_
    linarith
  rw [Kcx, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have h9 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h9]
  gcongr
  nlinarith [Real.pi_gt_three]
end

/-- Bound on the circle of radius `D1`. -/
noncomputable def M1b (k μ B D1 R0 : ℝ) (cN : ℕ) : ℝ :=
  μ * (Real.exp (k * D1) * B) + 4 * Real.pi * D1 * (B + μ * (B + cN * (Real.exp (2 * k * (2 * R0)) / (5 * D1) * B + B)))

theorem branch {k μ σ B τ D1 D2 M2 h rs R0 : ℝ} {m1 m2 : ℕ} {N : Finset E3} {w e : E3} (hw : w ∈ N) (he : ‖e‖ = 1)
    (hk : 0 ≤ k) (hμ : 0 < μ) (hB : 0 ≤ B) (hh : 0 < h) (hD1 : 2 * h < D1) (hDτ : D1 < τ)
    (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2) (hkh : k * (2 * h) ≤ 1)
    (hsep : ∀ w' ∈ N, w' ≠ w → 5 * D1 ≤ dist w w') (hR0 : ∀ w' ∈ N, ‖w'‖ ≤ R0)
    {D0 : E3 → ℝ} {P H : E3 → E3 → ℝ} {Dc : ℂ → ℂ} {Pc Hc : E3 → ℂ → ℂ} {Pt : ℂ → ℂ}
    (dD : DifferentiableOn ℂ Dc (ball 0 τ)) (bD : ∀ z ∈ ball (0 : ℂ) τ, ‖Dc z‖ ≤ B) (rD : ∀ t : ℝ, |t| < τ → Dc t = D0 (w + t • e))
    (dP : ∀ w' ∈ N, DifferentiableOn ℂ (Pc w') (ball 0 τ)) (bP : ∀ w' ∈ N, ∀ z ∈ ball (0 : ℂ) τ, ‖Pc w' z‖ ≤ B)
    (rP : ∀ w' ∈ N, ∀ t : ℝ, |t| < τ → Pc w' t = P (w + t • e) w')
    (dH : ∀ w' ∈ N, DifferentiableOn ℂ (Hc w') (ball 0 τ)) (bH : ∀ w' ∈ N, ∀ z ∈ ball (0 : ℂ) τ, ‖Hc w' z‖ ≤ B)
    (rH : ∀ w' ∈ N, ∀ t : ℝ, |t| < τ → Hc w' t = H (w + t • e) w')
    (dT : DiffContOnCl ℂ Pt (ball 0 D2)) (bT : ∀ z ∈ sphere (0 : ℂ) D2, ‖Pt z‖ ≤ M2)
    (rT : ∀ t : ℝ, |t| ≤ 2 * h → Pt t = Pc w t) (h2rs : 2 * h ≤ rs) (hrsD : rs < D2)
    (hσ : ∀ t : ℝ, h ≤ |t| → |t| ≤ 2 * h →
      |D0 (w + t • e) + μ * ∑ w' ∈ N, (kk k (w + t • e) w' * P (w + t • e) w' + H (w + t • e) w')| ≤ σ)
    (x : ℝ) (hx : |x| ≤ rs) :
    ‖Pt x‖ ≤ (2 * ((8 * Real.pi * h * σ) * (2 * Real.exp 1 * (2 * h + 2 * h) / h) ^ m1 +
          D1 * M1b k μ B D1 R0 N.card * (2 * h + 2 * h) ^ (m1 + 1) / ((D1 - 2 * h) ^ (m1 + 1) * (D1 - 2 * h))) / μ) *
        (2 * Real.exp 1 * (rs + 2 * h) / (2 * (2 * h))) ^ m2 +
      D2 * M2 * (rs + 2 * h) ^ (m2 + 1) / ((D2 - 2 * h) ^ (m2 + 1) * (D2 - rs)) := by
  have hD10 : 0 < D1 := by linarith
  set Hs : ℂ → ℂ := fun t => Dc t + μ * (Hc w t + ∑ w' ∈ N.erase w, (Kcx k (w - w') e t * Pc w' t + Hc w' t)) with hHs
  have hne : ∀ w' ∈ N.erase w, w' ∈ N ∧ w - w' ≠ 0 ∧ 5 * D1 ≤ ‖w - w'‖ ∧ ‖w - w'‖ ≤ 2 * R0 := by
    intro w' hw'
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hw'
    refine ⟨h2, sub_ne_zero.mpr (Ne.symm h1), ?_, ?_⟩
    · rw [← dist_eq_norm]; exact hsep w' h2 h1
    · have := norm_sub_le w w'; have := hR0 w hw; have := hR0 w' h2; linarith
  have hsub : closedBall (0 : ℂ) D1 ⊆ ball 0 τ := closedBall_subset_ball hDτ
  have dHs : ∀ z ∈ closedBall (0 : ℂ) D1, DifferentiableAt ℂ Hs z := by
    intro z hz
    have hz' := hsub hz
    have hzn : ‖z‖ ≤ D1 := by simpa using hz
    have nb := isOpen_ball.mem_nhds hz'
    refine (dD.differentiableAt nb).add (((dH w hw).differentiableAt nb).add (DifferentiableAt.fun_sum fun w' hw' => ?_) |>.const_mul _)
    obtain ⟨h1, h2, h3, -⟩ := hne w' hw'
    exact ((Kcx_diff he h2 (by linarith) k).mul ((dP w' h1).differentiableAt nb)).add ((dH w' h1).differentiableAt nb)
  have dcos : ∀ z, DifferentiableAt ℂ (fun t : ℂ => (μ : ℂ) * Complex.cos (k * t)) z := fun z => by fun_prop
  have hid : ∀ z, DifferentiableAt ℂ (fun t : ℂ => (4 * Real.pi : ℂ) * t) z := fun z => by fun_prop
  set Fp : ℂ → ℂ := fun t => (μ : ℂ) * Complex.cos (k * t) * Pc w t + 4 * Real.pi * t * Hs t with hFp
  set Fm : ℂ → ℂ := fun t => (μ : ℂ) * Complex.cos (k * t) * Pc w t - 4 * Real.pi * t * Hs t with hFm
  have dFp : ∀ z ∈ closedBall (0 : ℂ) D1, DifferentiableAt ℂ Fp z ∧ DifferentiableAt ℂ Fm z := by
    intro z hz
    have nb := isOpen_ball.mem_nhds (hsub hz)
    have a1 := (dcos z).mul ((dP w hw).differentiableAt nb)
    have a2 := (hid z).mul (dHs z hz)
    exact ⟨a1.add a2, a1.sub a2⟩
  have mk : ∀ {G : ℂ → ℂ}, (∀ z ∈ closedBall (0 : ℂ) D1, DifferentiableAt ℂ G z) → DiffContOnCl ℂ G (ball 0 D1) := by
    intro G hG
    refine ⟨fun z hz => (hG z (ball_subset_closedBall hz)).differentiableWithinAt, ?_⟩
    rw [closure_ball _ hD10.ne']
    exact fun z hz => (hG z hz).continuousAt.continuousWithinAt
  have bcos : ∀ z ∈ sphere (0 : ℂ) D1, ‖Complex.cos (k * z)‖ ≤ Real.exp (k * D1) := by
    intro z hz
    have hzn : ‖(k : ℂ) * z‖ = k * D1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk, mem_sphere_zero_iff_norm.mp hz]
    set y := (k : ℂ) * z
    have h5 : ‖Complex.exp (y * Complex.I)‖ ≤ Real.exp ‖y‖ := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one]
    have h6 : ‖Complex.exp (-y * Complex.I)‖ ≤ Real.exp ‖y‖ := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, norm_neg]
    rw [Complex.cos, norm_div, ← hzn]
    have h7 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h7, div_le_iff₀ (by norm_num)]
    refine (norm_add_le _ _).trans ?_
    linarith
  have bHs : ∀ z ∈ sphere (0 : ℂ) D1, ‖Hs z‖ ≤ B + μ * (B + N.card * (Real.exp (2 * k * (2 * R0)) / (5 * D1) * B + B)) := by
    intro z hz
    have hz' := hsub (sphere_subset_closedBall hz)
    have hzn : ‖z‖ = D1 := mem_sphere_zero_iff_norm.mp hz
    refine (norm_add_le _ _).trans (add_le_add (bD z hz') ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add (bH w hw z hz') ?_)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp (2 * k * (2 * R0)) / (5 * D1) * B + B) fun w' hw' => ?_).trans ?_
    · obtain ⟨h1, h2, h3, h4⟩ := hne w' hw'
      refine (norm_add_le _ _).trans (add_le_add ?_ (bH w' h1 z hz'))
      rw [norm_mul]
      refine mul_le_mul ((Kcx_bd he h2 (by linarith) hk).trans ?_) (bP w' h1 z hz') (norm_nonneg _) (by positivity)
      gcongr
    · rw [nsmul_eq_mul]
      have : ((N.erase w).card : ℝ) ≤ N.card := by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
      gcongr
  have b1 : ∀ z ∈ sphere (0 : ℂ) D1, ‖(μ : ℂ) * Complex.cos (k * z) * Pc w z‖ ≤ μ * (Real.exp (k * D1) * B) := by
    intro z hz
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ, mul_assoc]
    have := bcos z hz; have := bP w hw z (hsub (sphere_subset_closedBall hz))
    gcongr
  have b2 : ∀ z ∈ sphere (0 : ℂ) D1, ‖4 * (Real.pi : ℂ) * z * Hs z‖ ≤
      4 * Real.pi * D1 * (B + μ * (B + N.card * (Real.exp (2 * k * (2 * R0)) / (5 * D1) * B + B))) := by
    intro z hz
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      mem_sphere_zero_iff_norm.mp hz]
    have h9 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h9]
    have := bHs z hz
    have := Real.pi_pos
    gcongr
  -- values on the real axis
  have hreal : ∀ t : ℝ, |t| ≤ 2 * h → t ≠ 0 →
      Hs t = ((D0 (w + t • e) + μ * ∑ w' ∈ N, (kk k (w + t • e) w' * P (w + t • e) w' + H (w + t • e) w') : ℝ) : ℂ) -
        (μ : ℂ) * ((kk k (w + t • e) w : ℝ) : ℂ) * Pc w t := by
    intro t ht _
    have ht' : |t| < τ := by linarith
    rw [← Finset.add_sum_erase N _ hw]
    simp only [hHs]
    rw [rD t ht', rH w hw t ht', rP w hw t ht']
    have e1 : ∑ w' ∈ N.erase w, (Kcx k (w - w') e (t : ℂ) * Pc w' t + Hc w' t) =
        ((∑ w' ∈ N.erase w, (kk k (w + t • e) w' * P (w + t • e) w' + H (w + t • e) w') : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun w' hw' => ?_
      obtain ⟨h1, -⟩ := hne w' hw'
      rw [Kcx_real, rP w' h1 t ht', rH w' h1 t ht']
    rw [e1]; push_cast; ring
  have hkkw : ∀ t : ℝ, t ≠ 0 → 4 * Real.pi * |t| * kk k (w + t • e) w = Real.cos (k * t) := by
    intro t ht
    have hd : dist (w + t • e) w = |t| := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]
    have h1 : |t| ≠ 0 := abs_ne_zero.mpr ht
    have h2 : Real.cos (k * |t|) = Real.cos (k * t) := by
      rw [← Real.cos_abs (k * t), abs_mul, abs_of_nonneg hk]
    rw [kk, hd, ← h2]; have := Real.pi_ne_zero; field_simp
  have hcosc : ∀ t : ℝ, Complex.cos ((k : ℂ) * t) = ((Real.cos (k * t) : ℝ) : ℂ) := fun t => by push_cast; rfl
  have hval : ∀ t : ℝ, t ≠ 0 → |t| ≤ 2 * h → h ≤ |t| →
      ‖(μ : ℂ) * Complex.cos (k * t) * Pc w t + 4 * Real.pi * |t| * Hs t‖ ≤ 8 * Real.pi * h * σ := by
    intro t h0 h1 h2
    have e1 : (μ : ℂ) * Complex.cos (k * t) * Pc w t + 4 * Real.pi * |t| * Hs t =
        ((4 * Real.pi * |t| * (D0 (w + t • e) + μ * ∑ w' ∈ N, (kk k (w + t • e) w' * P (w + t • e) w' + H (w + t • e) w')) : ℝ) : ℂ) := by
      rw [hreal t h1 h0, hcosc, ← hkkw t h0]; push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by have := Real.pi_pos; positivity)]
    have h3 := hσ t h2 h1
    have h4 : 0 ≤ σ := (abs_nonneg _).trans h3
    have := Real.pi_pos
    calc _ ≤ 4 * Real.pi * (2 * h) * σ := by gcongr
      _ = _ := by ring
  refine PL.poles_step2 hm1 hm2 hh hμ hD1 (mk fun z hz => (dFp z hz).1) (mk fun z hz => (dFp z hz).2) ?_ ?_ ?_ ?_ ?_
    (by rwa [abs_of_nonneg hk]) dT bT h2rs hrsD x hx
  · intro z hz; exact (norm_add_le _ _).trans (add_le_add (b1 z hz) (b2 z hz))
  · intro z hz; exact (norm_sub_le _ _).trans (add_le_add (b1 z hz) (b2 z hz))
  · intro t h1 h2
    have h3 : |t| = t := abs_of_pos (hh.trans_le h1)
    have := hval t (hh.trans_le h1).ne' (by rw [h3]; exact h2) (by rw [h3]; exact h1)
    rw [h3] at this; exact this
  · intro t h1 h2
    have h0 : t < 0 := by linarith
    have h3 : |t| = -t := abs_of_neg h0
    have := hval t h0.ne (by rw [h3]; linarith) (by rw [h3]; linarith)
    rw [h3] at this
    have e2 : Fm t = (μ : ℂ) * Complex.cos (k * t) * Pc w t + 4 * Real.pi * ((-t : ℝ) : ℂ) * Hs t := by
      simp only [hFm]; push_cast; ring
    rw [e2]; exact this
  · intro t ht
    simp only [hFp, hFm]
    rw [rT t ht, hcosc]; push_cast; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.branch
