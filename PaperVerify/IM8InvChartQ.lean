import PaperVerify.IM8InvChart

/-!
# Quantitative form of the inverse chart

* `re_sqrt_nonneg`: the principal square root has real part `≥ 0`; `sqrt_sq'`: `(a^{1/2})² = a`;
* **`sqrt_near`**: `r > 0` ⇒ `‖a^{1/2} − r‖ ≤ ‖a − r²‖/r`;
* `cdot_dev`: `‖zᵢ − r₀uᵢ‖ ≤ δ`, `|aᵢ| ≤ 1` ⇒ `‖z·a − r₀(u·a)‖ ≤ 3δ`;
* **`inv_chart_quant`**: `u, v, w` orthonormal, and the coordinates of `z` and of the real point `r₀u` (`r₀ > 0`)
  differ by `≤ δ ≤ r₀/100` ⇒ there are `ρ, α, β` with `z = ρ·φ(α,β)`, `‖ρ − r₀‖ ≤ 7δ`,
  `|Im α|, |Im β| ≤ 32δ/r₀`.
  This is the statement in Step 3 of steerlem that the inverse chart is defined on a uniform neighborhood and
  the two angles are O(d′); together with `IM8ColBound.col_bound`, the column bound of Step 3 holds in the
  complex `r₀/100`-neighborhood of the real sphere.
-/

open Complex

namespace PaperVerify.IM8

theorem re_sqrt_nonneg (a : ℂ) : 0 ≤ (a ^ (2⁻¹ : ℂ)).re := by
  by_cases ha : a = 0
  · rw [ha, zero_cpow (by norm_num)]; simp
  rw [cpow_def_of_ne_zero ha, exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · have h1 := neg_pi_lt_arg a
    have : (log a * 2⁻¹).im = a.arg / 2 := by simp [log_im]; ring
    rw [this]; linarith
  · have h1 := arg_le_pi a
    have : (log a * 2⁻¹).im = a.arg / 2 := by simp [log_im]; ring
    rw [this]; linarith

theorem sqrt_sq' (a : ℂ) : (a ^ (2⁻¹ : ℂ)) ^ 2 = a := by
  have h := cpow_nat_inv_pow a (n := 2) (by norm_num)
  push_cast at h; exact h

theorem sqrt_near (a : ℂ) {r : ℝ} (hr : 0 < r) : ‖a ^ (2⁻¹ : ℂ) - r‖ ≤ ‖a - (r : ℂ) ^ 2‖ / r := by
  set b := a ^ (2⁻¹ : ℂ)
  have hb : b ^ 2 = a := sqrt_sq' a
  have hre : r ≤ ‖b + r‖ := by
    have h1 : (b + r).re = b.re + r := by simp
    have h2 := re_le_norm (b + r)
    have h3 : 0 ≤ b.re := re_sqrt_nonneg a
    linarith
  have hfac : a - (r : ℂ) ^ 2 = (b - r) * (b + r) := by rw [← hb]; ring
  rw [le_div_iff₀ hr, hfac, norm_mul]
  exact mul_le_mul_of_nonneg_left hre (norm_nonneg _)

theorem unit_coord_le (u : Fin 3 → ℝ) (hu : ∑ i, u i * u i = 1) (i : Fin 3) : |u i| ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg (u j))
    (Finset.mem_univ i)
  rw [hu] at h
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem cdot_dev (z : Fin 3 → ℂ) (u a : Fin 3 → ℝ) (ha : ∀ i, |a i| ≤ 1) {r₀ δ : ℝ}
    (hz : ∀ i, ‖z i - r₀ * u i‖ ≤ δ) :
    ‖cdot z a - r₀ * ∑ i, u i * a i‖ ≤ 3 * δ := by
  have e : cdot z a - r₀ * ∑ i, u i * a i = ∑ i, (z i - r₀ * u i) * a i := by
    simp only [cdot]; push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  calc ‖∑ i, (z i - r₀ * u i) * (a i : ℂ)‖ ≤ ∑ i, ‖(z i - r₀ * u i) * (a i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, δ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h0 : 0 ≤ ‖z i - r₀ * u i‖ := norm_nonneg _
        nlinarith [hz i, ha i, abs_nonneg (a i)]
    _ = 3 * δ := by simp

theorem dot_frame (u v w : Fin 3 → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (z : Fin 3 → ℂ) : ∑ i, z i * z i = cdot z u ^ 2 + cdot z v ^ 2 + cdot z w ^ 2 := by
  have hfc := frame_complete u v w hu hv hw huv huw hvw z
  have hu' : (∑ i, (u i : ℂ) * u i) = 1 := by exact_mod_cast hu
  have hv' : (∑ i, (v i : ℂ) * v i) = 1 := by exact_mod_cast hv
  have hw' : (∑ i, (w i : ℂ) * w i) = 1 := by exact_mod_cast hw
  have huv' : (∑ i, (u i : ℂ) * v i) = 0 := by exact_mod_cast huv
  have huw' : (∑ i, (u i : ℂ) * w i) = 0 := by exact_mod_cast huw
  have hvw' : (∑ i, (v i : ℂ) * w i) = 0 := by exact_mod_cast hvw
  simp only [Fin.sum_univ_three] at hu' hv' hw' huv' huw' hvw' ⊢
  rw [hfc 0, hfc 1, hfc 2]
  set a := cdot z u; set b := cdot z v; set d := cdot z w
  linear_combination (a ^ 2) * hu' + (b ^ 2) * hv' + (d ^ 2) * hw' + (2 * a * b) * huv'
    + (2 * a * d) * huw' + (2 * b * d) * hvw'

/-- **Quantitative inverse chart**. -/
theorem inv_chart_quant (u v w : Fin 3 → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    {r₀ δ : ℝ} (hr : 0 < r₀) (hδ0 : 0 ≤ δ) (hδ : δ ≤ r₀ / 100)
    (z : Fin 3 → ℂ) (hz : ∀ i, ‖z i - r₀ * u i‖ ≤ δ) :
    ∃ ρ α β : ℂ, z = ρ • ang u v w 1 (α, β) ∧ ‖ρ - r₀‖ ≤ 7 * δ ∧
      |α.im| ≤ 32 * (δ / r₀) ∧ |β.im| ≤ 32 * (δ / r₀) := by
  have hvu : ∑ i, v i * u i = 0 := by rw [← huv]; congr 1; funext i; ring
  have hwu : ∑ i, w i * u i = 0 := by rw [← huw]; congr 1; funext i; ring
  set X := cdot z u; set Y := cdot z v; set Z := cdot z w
  have hX : ‖X - r₀‖ ≤ 3 * δ := by
    have := cdot_dev z u u (unit_coord_le u hu) hz; rw [hu] at this; simpa using this
  have hY : ‖Y‖ ≤ 3 * δ := by
    have := cdot_dev z u v (unit_coord_le v hv) hz; rw [huv] at this; simpa using this
  have hZ : ‖Z‖ ≤ 3 * δ := by
    have := cdot_dev z u w (unit_coord_le w hw) hz; rw [huw] at this; simpa using this
  set t := δ / r₀
  have ht0 : 0 ≤ t := div_nonneg hδ0 hr.le
  have ht : t ≤ 1 / 100 := by rw [div_le_iff₀ hr]; linarith
  have hδt : δ = t * r₀ := by simp only [t]; field_simp
  -- z·z and r₀²
  have hzz := dot_frame u v w hu hv hw huv huw hvw z
  have hzzr : ‖(∑ i, z i * z i) - (r₀ : ℂ) ^ 2‖ ≤ 7 * r₀ * δ := by
    rw [hzz]
    have e : X ^ 2 + Y ^ 2 + Z ^ 2 - (r₀ : ℂ) ^ 2 = (X - r₀) * (X - r₀ + 2 * r₀) + Y ^ 2 + Z ^ 2 := by
      ring
    rw [e]
    have h1 : ‖X - r₀ + 2 * (r₀ : ℂ)‖ ≤ 3 * δ + 2 * r₀ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; norm_num; linarith
    calc ‖(X - r₀) * (X - r₀ + 2 * r₀) + Y ^ 2 + Z ^ 2‖
        ≤ ‖X - r₀‖ * ‖X - r₀ + 2 * (r₀ : ℂ)‖ + ‖Y‖ ^ 2 + ‖Z‖ ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          refine add_le_add ((norm_add_le _ _).trans ?_) (by rw [norm_pow])
          rw [norm_mul, norm_pow]
      _ ≤ 3 * δ * (3 * δ + 2 * r₀) + (3 * δ) ^ 2 + (3 * δ) ^ 2 := by
          gcongr
      _ ≤ 7 * r₀ * δ := by nlinarith
  -- ρ
  set ρ := (∑ i, z i * z i) ^ (2⁻¹ : ℂ)
  have hρsq : ρ ^ 2 = ∑ i, z i * z i := sqrt_sq' _
  have hρr : ‖ρ - r₀‖ ≤ 7 * δ := by
    have := sqrt_near (∑ i, z i * z i) hr
    refine this.trans ?_
    rw [div_le_iff₀ hr]; nlinarith
  have hρlo : 0.93 * r₀ ≤ ‖ρ‖ := by
    have := norm_sub_norm_le (r₀ : ℂ) ρ
    rw [norm_sub_rev] at this
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at this
    linarith
  have hρhi : ‖ρ‖ ≤ 1.07 * r₀ := by
    have := norm_le_norm_add_norm_sub' ρ (r₀ : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at this
    linarith
  have hρ0 : ρ ≠ 0 := by
    intro h; rw [h, norm_zero] at hρlo; linarith
  -- s
  set s := Z / ρ
  have hs : ‖s‖ ≤ 4 * t := by
    simp only [s]
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith
  -- c
  set c := (1 - s ^ 2) ^ (2⁻¹ : ℂ)
  have hcsq : c ^ 2 = 1 - s ^ 2 := sqrt_sq' _
  have hc1 : ‖c - 1‖ ≤ 16 * t ^ 2 := by
    have := sqrt_near (1 - s ^ 2) (r := 1) one_pos
    simp only [Complex.ofReal_one, one_pow, div_one, sub_sub_cancel_left, norm_neg, norm_pow] at this
    refine this.trans ?_
    nlinarith [norm_nonneg s]
  have hclo : 0.99 ≤ ‖c‖ := by
    have := norm_sub_norm_le (1 : ℂ) c
    rw [norm_sub_rev, norm_one] at this
    nlinarith
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hclo; linarith
  -- c + is
  have hcs1 : ‖c + I * s - 1‖ ≤ 5 * t := by
    calc ‖c + I * s - 1‖ = ‖(c - 1) + I * s‖ := by ring_nf
      _ ≤ ‖c - 1‖ + ‖I * s‖ := norm_add_le _ _
      _ ≤ 16 * t ^ 2 + 4 * t := by rw [norm_mul, norm_I, one_mul]; linarith
      _ ≤ 5 * t := by nlinarith
  have hcs0 : c + I * s ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, norm_one] at hcs1; linarith
  -- e
  set e := (X + I * Y) / (ρ * c)
  have hρc : 0.9 * r₀ ≤ ‖ρ * c‖ := by rw [norm_mul]; nlinarith
  have hρc0 : ρ * c ≠ 0 := mul_ne_zero hρ0 hc0
  have he1 : ‖e - 1‖ ≤ 16 * t := by
    have hnum : ‖X + I * Y - ρ * c‖ ≤ 14 * δ := by
      have e2 : X + I * Y - ρ * c = (X - r₀) + I * Y + ((r₀ : ℂ) - ρ) + ρ * (1 - c) := by ring
      rw [e2]
      have a1 : ‖I * Y‖ ≤ 3 * δ := by rw [norm_mul, norm_I, one_mul]; exact hY
      have a2 : ‖(r₀ : ℂ) - ρ‖ ≤ 7 * δ := by rw [norm_sub_rev]; exact hρr
      have a3 : ‖ρ * (1 - c)‖ ≤ 1.07 * r₀ * (16 * t ^ 2) := by
        rw [norm_mul, norm_sub_rev]
        exact mul_le_mul hρhi hc1 (norm_nonneg _) (by linarith)
      have a4 : 1.07 * r₀ * (16 * t ^ 2) ≤ δ := by rw [hδt]; nlinarith
      calc _ ≤ ‖X - r₀‖ + ‖I * Y‖ + ‖(r₀ : ℂ) - ρ‖ + ‖ρ * (1 - c)‖ := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        _ ≤ 14 * δ := by linarith
    have e3 : e - 1 = (X + I * Y - ρ * c) / (ρ * c) := by
      simp only [e]; field_simp
    rw [e3, norm_div, div_le_iff₀ (by linarith)]
    calc ‖X + I * Y - ρ * c‖ ≤ 14 * δ := hnum
      _ ≤ 16 * t * (0.9 * r₀) := by rw [hδt]; nlinarith
      _ ≤ 16 * t * ‖ρ * c‖ := mul_le_mul_of_nonneg_left hρc (by positivity)
  have he0 : e ≠ 0 := by
    intro h; rw [h, zero_sub, norm_neg, norm_one] at he1; linarith
  obtain ⟨hzr, hima, himb⟩ := inv_chart u v w hu hv hw huv huw hvw z hρ0 hρsq rfl hcsq hc0 hcs0
    rfl he0
  refine ⟨ρ, _, _, hzr, hρr, ?_, ?_⟩
  · rw [hima]
    refine (log_norm_small (by linarith)).trans ?_; linarith
  · rw [himb]
    refine (log_norm_small (by linarith)).trans ?_; linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sqrt_near
#print axioms PaperVerify.IM8.inv_chart_quant
