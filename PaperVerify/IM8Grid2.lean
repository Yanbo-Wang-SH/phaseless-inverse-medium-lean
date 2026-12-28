import PaperVerify.IM8Grid

/-!
# (eq:grid): construction of the approximation and conclusion

See the description in `IM8Grid.lean`. `grid_taylor`: Lagrange interpolation at `a+1` equispaced nodes in the second
coordinate (error from `hermite_remainder`), and at each node the Taylor polynomial of degree `a` in the first
coordinate (error from `taylor_approx`, times the nodal factor `(2e)^a`, see `nodal_factor`).
-/

open Polynomial Metric Finset Complex

namespace PaperVerify.IM8

lemma eqNode_abs {s : ℝ} (hs : 0 < s) {a : ℕ} (ha : 1 ≤ a) {j : ℕ} (hj : j ≤ a) :
    |-s + j * (2 * s / a)| ≤ s := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have hjm : (j : ℝ) ≤ a := by exact_mod_cast hj
  have h1 : (j : ℝ) * (2 * s / a) ≤ 2 * s := by
    rw [mul_div_assoc', div_le_iff₀ ha0]; nlinarith
  have h2 : (0 : ℝ) ≤ j * (2 * s / a) := by positivity
  rw [abs_le]; constructor <;> linarith

lemma eqNode_inj {s : ℝ} (hs : 0 < s) {a : ℕ} (ha : 1 ≤ a) :
    Set.InjOn (eqNode (-s) (2 * s) a) (range (a + 1) : Finset ℕ) := by
  intro i _ j _ hij
  unfold eqNode at hij
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have h1 : -s + (i : ℝ) * (2 * s / a) = -s + (j : ℝ) * (2 * s / a) :=
    Complex.ofReal_injective hij
  have h2 : (0 : ℝ) < 2 * s / a := by positivity
  have h3 : (i : ℝ) = j := by
    have : (i : ℝ) * (2 * s / a) = (j : ℝ) * (2 * s / a) := by linarith
    exact mul_right_cancel₀ h2.ne' this
  exact_mod_cast h3

/-- Approximation of coordinate degree ≤ a. -/
theorem grid_taylor {G : ℂ → ℂ → ℂ} {c1 c2 s ϱ Mϱ : ℝ} {a : ℕ} (ha : 1 ≤ a) (hs : 0 < s)
    (hsϱ : 4 * s ≤ ϱ)
    (hG1 : ∀ y : ℝ, |y - c2| ≤ s →
      DifferentiableOn ℂ (fun z => G z y) (closedBall (c1 : ℂ) ϱ) ∧
        ∀ z ∈ closedBall (c1 : ℂ) ϱ, ‖G z y‖ ≤ Mϱ)
    (hG2 : ∀ x : ℝ, |x - c1| ≤ s →
      DifferentiableOn ℂ (fun w => G x w) (closedBall (c2 : ℂ) ϱ) ∧
        ∀ w ∈ closedBall (c2 : ℂ) ϱ, ‖G x w‖ ≤ Mϱ) :
    ∃ P : ℝ × ℝ → ℂ, Continuous P ∧ IsCoordPoly a P ∧
      ∀ x y : ℝ, |x - c1| ≤ s → |y - c2| ≤ s →
        ‖G x y - P (x, y)‖ ≤ 3 * Mϱ * (8 * s / ϱ) ^ (a + 1) := by
  classical
  have hϱ : 0 < ϱ := by linarith
  have hM0 : 0 ≤ Mϱ := (norm_nonneg _).trans
    ((hG1 c2 (by simp [hs.le])).2 (c1 : ℂ) (mem_closedBall_self hϱ.le))
  set v : ℕ → ℂ := eqNode (-s) (2 * s) a with hv
  set yv : ℕ → ℝ := fun j => -s + j * (2 * s / a) with hyv
  have hvy : ∀ j, v j = (yv j : ℂ) := fun j => rfl
  have hyvb : ∀ j ∈ range (a + 1), |yv j| ≤ s := fun j hj =>
    eqNode_abs hs ha (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hinj := eqNode_inj hs ha
  -- Taylor polynomial
  have hT : ∀ j : ℕ, ∃ T : ℂ[X], T.natDegree ≤ a ∧ (j ∈ range (a + 1) →
      ∀ z : ℂ, ‖z - c1‖ ≤ s →
        ‖G z ((c2 + yv j : ℝ) : ℂ) - T.eval z‖ ≤ 4 / 3 * Mϱ * (s / ϱ) ^ (a + 1)) := by
    intro j
    by_cases hj : j ∈ range (a + 1)
    · have hyj : |(c2 + yv j) - c2| ≤ s := by rw [add_sub_cancel_left]; exact hyvb j hj
      obtain ⟨hd, hb⟩ := hG1 (c2 + yv j) hyj
      obtain ⟨T, hTd, hTa⟩ := taylor_approx hϱ hs.le hsϱ hd hb a
      exact ⟨T, hTd, fun _ => hTa⟩
    · exact ⟨0, by simp, fun h => absurd h hj⟩
  choose T hTdeg hTapp using hT
  set ℓ : ℕ → ℂ[X] := fun j => Lagrange.basis (range (a + 1)) v j with hℓ
  have hℓdeg : ∀ j ∈ range (a + 1), (ℓ j).natDegree ≤ a := by
    intro j hj
    rw [hℓ]; simp only
    rw [Lagrange.natDegree_basis hinj hj, Finset.card_range]; omega
  set P : ℝ × ℝ → ℂ := fun q => ∑ j ∈ range (a + 1),
    (ℓ j).eval ((q.2 - c2 : ℝ) : ℂ) * (T j).eval (q.1 : ℂ) with hP
  refine ⟨P, ?_, ⟨?_, ?_⟩, ?_⟩
  · -- continuity
    simp only [hP]
    refine continuous_finsetSum _ fun j _ => ?_
    exact ((ℓ j).continuous.comp (continuous_ofReal.comp (continuous_snd.sub continuous_const))).mul
      ((T j).continuous.comp (continuous_ofReal.comp continuous_fst))
  · -- fix y
    intro y
    refine ⟨∑ j ∈ range (a + 1), C ((ℓ j).eval ((y - c2 : ℝ) : ℂ)) * T j, ?_, fun x => ?_⟩
    · exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (hTdeg j)
    · simp only [hP, eval_finsetSum, eval_mul, eval_C]
  · -- fix x
    intro x
    refine ⟨∑ j ∈ range (a + 1), C ((T j).eval (x : ℂ)) * (ℓ j).comp (X - C (c2 : ℂ)), ?_,
      fun y => ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
      refine natDegree_comp_le.trans ?_
      calc (ℓ j).natDegree * (X - C (c2 : ℂ)).natDegree ≤ a * 1 :=
            Nat.mul_le_mul (hℓdeg j hj) (natDegree_X_sub_C_le _)
        _ = a := mul_one a
    · simp only [hP, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_sub, mul_comm]
  · -- error
    intro x y hx hy
    obtain ⟨hdx, hbx⟩ := hG2 x hx
    set fx : ℂ → ℂ := fun w => G x ((c2 : ℂ) + w) with hfx
    have hball : ∀ w ∈ closedBall (0 : ℂ) ϱ, (c2 : ℂ) + w ∈ closedBall (c2 : ℂ) ϱ := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      simpa using hw
    have hfxd : DifferentiableOn ℂ fx (closedBall (0 : ℂ) ϱ) :=
      hdx.comp ((differentiable_id.const_add _).differentiableOn) hball
    have hfxc : DiffContOnCl ℂ fx (ball (0 : ℂ) ϱ) := hfxd.diffContOnCl_ball le_rfl
    set yy : ℂ := ((y - c2 : ℝ) : ℂ) with hyy
    have hyyn : ‖yy‖ ≤ s := by rw [hyy, Complex.norm_real, Real.norm_eq_abs]; exact hy
    have hvn : ∀ j ∈ range (a + 1), ‖v j‖ ≤ s := by
      intro j hj; rw [hvy, Complex.norm_real, Real.norm_eq_abs]; exact hyvb j hj
    have hA : ∀ j ∈ range (a + 1), ‖yy - v j‖ ≤ 2 * s := by
      intro j hj
      have := norm_sub_le yy (v j)
      linarith [hvn j hj]
    -- first term: interpolation error
    have hR := hermite_remainder (s := range (a + 1)) (v := v) hinj ⟨0, by simp⟩ hϱ hfxc
      (x := yy) (M := Mϱ) (A := 2 * s) (ρn := ϱ - s) (ρx := ϱ - s) (by linarith) (by linarith)
      (fun z hz => hbx _ (hball z (sphere_subset_closedBall hz)))
      (fun z hz j hj => by
        rw [mem_sphere_zero_iff_norm] at hz
        have := norm_sub_norm_le z (v j)
        linarith [hvn j hj])
      (fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz
        have := norm_sub_norm_le z yy
        linarith)
      (fun j hj => by linarith [hvn j hj]) (by linarith) hA
    rw [Finset.card_range] at hR
    have hR' : ϱ * Mϱ * (2 * s) ^ (a + 1) / ((ϱ - s) ^ (a + 1) * (ϱ - s)) ≤
        4 / 3 * Mϱ * (8 * s / ϱ) ^ (a + 1) := by
      have hqpos : 0 < ϱ - s := by linarith
      have eL : ϱ * Mϱ * (2 * s) ^ (a + 1) / ((ϱ - s) ^ (a + 1) * (ϱ - s)) =
          Mϱ * (ϱ / (ϱ - s)) * (2 * s / (ϱ - s)) ^ (a + 1) := by
        rw [div_pow]; field_simp
      have h1 : ϱ / (ϱ - s) ≤ 4 / 3 := by rw [div_le_iff₀ hqpos]; linarith
      have h2 : 2 * s / (ϱ - s) ≤ 8 * s / ϱ := by
        rw [div_le_div_iff₀ hqpos hϱ]; nlinarith
      calc ϱ * Mϱ * (2 * s) ^ (a + 1) / ((ϱ - s) ^ (a + 1) * (ϱ - s))
          = Mϱ * (ϱ / (ϱ - s)) * (2 * s / (ϱ - s)) ^ (a + 1) := eL
        _ ≤ Mϱ * (4 / 3) * (8 * s / ϱ) ^ (a + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hM0)
              (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)
              (mul_nonneg hM0 (by norm_num))
        _ = 4 / 3 * Mϱ * (8 * s / ϱ) ^ (a + 1) := by ring
    -- write out the interpolation polynomial
    have hI : (Lagrange.interpolate (range (a + 1)) v (fun j => fx (v j))).eval yy =
        ∑ j ∈ range (a + 1), (ℓ j).eval yy * G x ((c2 + yv j : ℝ) : ℂ) := by
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_C, mul_comm, hfx, hvy]
      simp only [hℓ]
      push_cast; rfl
    -- second term: Taylor error times the nodal factor
    have hE2 : ‖(Lagrange.interpolate (range (a + 1)) v (fun j => fx (v j))).eval yy - P (x, y)‖ ≤
        4 / 3 * Mϱ * (8 * s / ϱ) ^ (a + 1) := by
      rw [hI]
      simp only [hP]
      rw [← Finset.sum_sub_distrib]
      have hnod := nodal_factor ha (-s) (h₀ := 2 * s) (by linarith) (x := yy) (A := 2 * s)
        (fun j hj => by simpa [hv] using hA j hj)
      rw [show 2 * Real.exp 1 * (2 * s) / (2 * s) = 2 * Real.exp 1 by field_simp] at hnod
      have hx' : ‖(x : ℂ) - c1‖ ≤ s := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hx
      calc ‖∑ j ∈ range (a + 1), ((ℓ j).eval yy * G x ((c2 + yv j : ℝ) : ℂ) -
            (ℓ j).eval ((y - c2 : ℝ) : ℂ) * (T j).eval (x : ℂ))‖
          ≤ ∑ j ∈ range (a + 1), ‖(ℓ j).eval yy‖ * (4 / 3 * Mϱ * (s / ϱ) ^ (a + 1)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
            rw [← hyy, ← mul_sub, norm_mul]
            exact mul_le_mul_of_nonneg_left (hTapp j hj (x : ℂ) hx') (norm_nonneg _)
        _ = (∑ j ∈ range (a + 1), ‖(ℓ j).eval yy‖) * (4 / 3 * Mϱ * (s / ϱ) ^ (a + 1)) := by
            rw [Finset.sum_mul]
        _ ≤ (2 * Real.exp 1) ^ a * (4 / 3 * Mϱ * (s / ϱ) ^ (a + 1)) :=
            mul_le_mul_of_nonneg_right (by simpa [hℓ, hv] using hnod)
              (mul_nonneg (mul_nonneg (by norm_num) hM0) (by positivity))
        _ ≤ 4 / 3 * Mϱ * (8 * s / ϱ) ^ (a + 1) := by
            have he : 2 * Real.exp 1 ≤ 8 := by
              have := Real.exp_one_lt_d9; norm_num at this; linarith
            have h8 : (2 * Real.exp 1) ^ a ≤ 8 ^ (a + 1) :=
              (pow_le_pow_left₀ (by positivity) he a).trans
                (pow_le_pow_right₀ (by norm_num) (Nat.le_succ a))
            have hs0 : 0 ≤ 4 / 3 * Mϱ * (s / ϱ) ^ (a + 1) :=
              mul_nonneg (mul_nonneg (by norm_num) hM0) (by positivity)
            calc (2 * Real.exp 1) ^ a * (4 / 3 * Mϱ * (s / ϱ) ^ (a + 1))
                ≤ 8 ^ (a + 1) * (4 / 3 * Mϱ * (s / ϱ) ^ (a + 1)) :=
                  mul_le_mul_of_nonneg_right h8 hs0
              _ = 4 / 3 * Mϱ * (8 * s / ϱ) ^ (a + 1) := by
                  rw [mul_div_assoc, mul_pow]; ring
    -- combine
    have hGx : G x y = fx yy := by
      simp only [hfx, hyy]; congr 1; push_cast; ring
    rw [hGx]
    have htri := norm_sub_le_norm_sub_add_norm_sub (fx yy)
      ((Lagrange.interpolate (range (a + 1)) v (fun j => fx (v j))).eval yy) (P (x, y))
    have h1 := hR.trans hR'
    have hnn : 0 ≤ Mϱ * (8 * s / ϱ) ^ (a + 1) := mul_nonneg hM0 (by positivity)
    linarith

/-- **(eq:grid)**: `sup_Q |G| ≤ 2 max_{nodes} |G| + 9 M_ϱ (8s/ϱ)^{a+1}`. -/
theorem eq_grid {G : ℂ → ℂ → ℂ} {c1 c2 s ϱ Mϱ δ m : ℝ} {a : ℕ} (ha : 1 ≤ a) (hs : 0 < s)
    (hsϱ : 4 * s ≤ ϱ)
    (hG1 : ∀ y : ℝ, |y - c2| ≤ s →
      DifferentiableOn ℂ (fun z => G z y) (closedBall (c1 : ℂ) ϱ) ∧
        ∀ z ∈ closedBall (c1 : ℂ) ϱ, ‖G z y‖ ≤ Mϱ)
    (hG2 : ∀ x : ℝ, |x - c1| ≤ s →
      DifferentiableOn ℂ (fun w => G x w) (closedBall (c2 : ℂ) ϱ) ∧
        ∀ w ∈ closedBall (c2 : ℂ) ϱ, ‖G x w‖ ≤ Mϱ)
    (Gn : Set (ℝ × ℝ))
    (hcov : ∀ z ∈ sq (c1 - s) (c2 - s) (2 * s), ∃ g ∈ Gn, g ∈ sq (c1 - s) (c2 - s) (2 * s) ∧
      |z.1 - g.1| ≤ δ ∧ |z.2 - g.2| ≤ δ)
    (hδ : 16 * (a : ℝ) ^ 2 * δ ≤ 2 * s)
    (hnet : ∀ g ∈ Gn, g ∈ sq (c1 - s) (c2 - s) (2 * s) → ‖G g.1 g.2‖ ≤ m) :
    ∀ z ∈ sq (c1 - s) (c2 - s) (2 * s),
      ‖G z.1 z.2‖ ≤ 2 * m + 9 * Mϱ * (8 * s / ϱ) ^ (a + 1) := by
  obtain ⟨P, hPc, hP, happ⟩ := grid_taylor ha hs hsϱ hG1 hG2
  have hmem : ∀ z ∈ sq (c1 - s) (c2 - s) (2 * s), |z.1 - c1| ≤ s ∧ |z.2 - c2| ≤ s := by
    rintro z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have h := grid_bound' hP hPc (by linarith : (0 : ℝ) < 2 * s) Gn hcov hδ
    (fun z => G z.1 z.2) (η := 3 * Mϱ * (8 * s / ϱ) ^ (a + 1))
    (fun z hz => by
      obtain ⟨h1, h2⟩ := hmem z hz
      exact happ z.1 z.2 h1 h2) hnet
  intro z hz
  have := h z hz
  linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.grid_taylor
#print axioms PaperVerify.IM8.eq_grid
