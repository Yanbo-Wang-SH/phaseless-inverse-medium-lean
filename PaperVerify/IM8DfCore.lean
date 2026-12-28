import PaperVerify.IM8DiffGlue2

/-!
# lem:diff: combining the constants

Let `F` be holomorphic in the complex `ρ`-neighbourhood of `[0,1]` with `‖F‖ ≤ B ≤ exp(n⁹)`, and let `‖F‖ ≤ M` on
`[0,1]`, `M ≥ exp(-n⁸)`. Then on all of `[0,1]` (endpoints included)
`‖F′‖ ≤ 64 n²⁰ρ⁻¹M`, `‖F″‖ ≤ 1200 n⁴⁰ρ⁻²M`. The truncation degree is `N = n¹⁰`, as in the paper.
-/

open Metric Set

namespace PaperVerify.IM8

theorem df_small {n : ℕ} (hn : 3 ≤ n) {B M : ℝ} (hBn : B ≤ Real.exp ((n : ℝ) ^ 9))
    (hMn : Real.exp (-(n : ℝ) ^ 8) ≤ M) : B * (1 / 2 : ℝ) ^ (n ^ 10) ≤ M := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 / 2 : ℝ) ^ (n ^ 10) = Real.exp (-((n : ℝ) ^ 10 * Real.log 2)) := by
    rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), one_div, inv_pow]
    congr 1
    rw [← Real.rpow_natCast]; push_cast; rfl
  have hl : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [h2]
  calc B * Real.exp (-((n : ℝ) ^ 10 * Real.log 2))
      ≤ Real.exp ((n : ℝ) ^ 9) * Real.exp (-((n : ℝ) ^ 10 * Real.log 2)) := by gcongr
    _ = Real.exp ((n : ℝ) ^ 9 - (n : ℝ) ^ 10 * Real.log 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(n : ℝ) ^ 8) := by
        apply Real.exp_le_exp.mpr
        have h8 : (0 : ℝ) < (n : ℝ) ^ 8 := by positivity
        have h1 : (n : ℝ) ^ 10 * 0.69 ≤ (n : ℝ) ^ 10 * Real.log 2 := by gcongr
        have h3 : (n : ℝ) + 1 ≤ 0.69 * (n : ℝ) ^ 2 := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 h8.le
        nlinarith
    _ ≤ M := hMn

theorem df_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E} {ρ B M : ℝ} {n : ℕ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hn : 3 ≤ n) (hB : 0 < B)
    (hF : ∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ F (closedBall (τ : ℂ) ρ))
    (hBd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (τ : ℂ) ρ, ‖F z‖ ≤ B)
    (hBn : B ≤ Real.exp ((n : ℝ) ^ 9)) (hMn : Real.exp (-(n : ℝ) ^ 8) ≤ M)
    (hM : ∀ τ ∈ Icc (0 : ℝ) 1, ‖F τ‖ ≤ M) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖deriv F τ‖ ≤ 64 * (n : ℝ) ^ 20 / ρ * M ∧ ‖deriv (deriv F) τ‖ ≤ 1200 * (n : ℝ) ^ 40 / ρ ^ 2 * M := by
  have hsm := df_small hn hBn hMn
  have hM0 : 0 < M := (Real.exp_pos _).trans_le hMn
  obtain ⟨r, hrdef⟩ : ∃ r, r = ρ / 8 := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; positivity
  have hρr : ρ = 8 * r := by rw [hrdef]; ring
  have hr8 : r ≤ 1 / 8 := by linarith
  obtain ⟨c, hc0, hc1, hcτ⟩ : ∃ c : ℝ, r ≤ c ∧ c ≤ 1 - r ∧ |τ - c| ≤ r := by
    refine ⟨max r (min τ (1 - r)), le_max_left _ _, max_le (by linarith) (min_le_right _ _), ?_⟩
    rw [abs_le]
    rcases le_total τ (1 - r) with h | h
    · rw [min_eq_left h]
      rcases le_total r τ with h' | h'
      · rw [max_eq_right h']; constructor <;> linarith
      · rw [max_eq_left h']; constructor <;> linarith [hτ.1]
    · rw [min_eq_right h, max_eq_right (by linarith)]; constructor <;> linarith [hτ.2]
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hMc : ∀ t : ℝ, |t - c| ≤ r → ‖F t‖ ≤ M := fun t ht => by
    rw [abs_le] at ht; exact hM t ⟨by linarith, by linarith⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = n ^ 10 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hN]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  rw [← hN] at hsm
  have hN20 : (n : ℝ) ^ 20 = (N : ℝ) ^ 2 := by rw [hN]; push_cast; ring
  have hN40 : (n : ℝ) ^ 40 = (N : ℝ) ^ 4 := by rw [hN]; push_cast; ring
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (1 / 2 : ℝ) ^ N := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  rw [← hδ] at hsm
  have hNN : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
  constructor
  · have h := vec_markov_scaled hr (by linarith : 4 * r ≤ ρ) hB (hF c hcI) (hBd c hcI) hMc N hcτ
    rw [← hδ] at h
    refine h.trans ?_
    rw [hN20, hρr]
    calc (M + 2 * B * δ) * (2 * (N : ℝ) ^ 2 / r) + 2 * B * δ / r
        ≤ (3 * M) * (2 * (N : ℝ) ^ 2 / r) + (2 * M * (N : ℝ) ^ 2) / r := by
          have : 2 * B * δ ≤ 2 * M := by linarith
          have h3 : 2 * B * δ ≤ 2 * M * (N : ℝ) ^ 2 := by nlinarith
          gcongr; linarith
      _ = 64 * (N : ℝ) ^ 2 / (8 * r) * M := by field_simp; ring
  · have h := lem_diff_second (h := 1) hr (by linarith : 8 * r ≤ ρ) hB one_pos (hF c hcI) (hBd c hcI) hMc N
      (s := τ) (by simpa using hcτ)
    rw [← hδ] at h
    simp only [Complex.ofReal_one, div_one, inv_one, one_mul] at h
    refine h.trans ?_
    obtain ⟨b, hb⟩ : ∃ b, b = B⁻¹ * M := ⟨_, rfl⟩
    have hBb : B * b = M := by rw [hb, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
    have hδb : δ ≤ b := by
      rw [hb, le_inv_mul_iff₀ hB]; exact hsm
    have hb0 : 0 < b := hδ0.trans_le hδb
    rw [← hb, hN40, hρr]
    have h1 : 2 / (8 * r) * ((8 * r / 2 * ((b + 2 * δ) * (2 * (N : ℝ) ^ 2 / r) + 2 * δ / r) + 2 * δ) *
        (2 * (N : ℝ) ^ 2 / r) + 2 * δ / r) ≤ 2 / (8 * r) * ((8 * r / 2 * ((b + 2 * b) * (2 * (N : ℝ) ^ 2 / r) +
          2 * b / r) + 2 * b) * (2 * (N : ℝ) ^ 2 / r) + 2 * b / r) := by gcongr
    refine (mul_le_mul_of_nonneg_left h1 hB.le).trans ?_
    have h2 : 2 / (8 * r) * ((8 * r / 2 * ((b + 2 * b) * (2 * (N : ℝ) ^ 2 / r) + 2 * b / r) + 2 * b) *
        (2 * (N : ℝ) ^ 2 / r) + 2 * b / r) =
        b * (12 * (N : ℝ) ^ 4 + 5 * (N : ℝ) ^ 2 + 1 / 2) / r ^ 2 := by field_simp; ring
    have h3 : 12 * (N : ℝ) ^ 4 + 5 * (N : ℝ) ^ 2 + 1 / 2 ≤ 1200 / 64 * (N : ℝ) ^ 4 := by nlinarith
    rw [h2]
    calc B * (b * (12 * (N : ℝ) ^ 4 + 5 * (N : ℝ) ^ 2 + 1 / 2) / r ^ 2)
        ≤ B * (b * (1200 / 64 * (N : ℝ) ^ 4) / r ^ 2) := by gcongr
      _ = 1200 * (N : ℝ) ^ 4 / (8 * r) ^ 2 * (B * b) := by field_simp; ring
      _ = _ := by rw [hBb]

/-- The complex derivative along a real line, in the arc length parameter. -/
theorem df_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E} {F' : E} {h s : ℝ}
    (hF : HasDerivAt F F' ((s / h : ℝ) : ℂ)) :
    HasDerivAt (fun s : ℝ => F ((s / h : ℝ) : ℂ)) (((h⁻¹ : ℝ) : ℂ) • F') s := by
  have h1 : HasDerivAt (fun s : ℝ => ((s / h : ℝ) : ℂ)) ((h⁻¹ : ℝ) : ℂ) s := by
    have : HasDerivAt (fun s : ℝ => s / h) h⁻¹ s := by
      simpa [one_div] using (hasDerivAt_id s).div_const h
    exact this.ofReal_comp
  exact hF.scomp s h1

/-- **Arc length form**: `w(s) = F(s/h)`, `0 ≤ s ≤ h`. -/
theorem df_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E} {ρ B M h : ℝ} {n : ℕ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hn : 3 ≤ n) (hB : 0 < B) (hh : 0 < h)
    (hF : ∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ F (closedBall (τ : ℂ) ρ))
    (hBd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (τ : ℂ) ρ, ‖F z‖ ≤ B)
    (hBn : B ≤ Real.exp ((n : ℝ) ^ 9)) (hMn : Real.exp (-(n : ℝ) ^ 8) ≤ M)
    (hM : ∀ τ ∈ Icc (0 : ℝ) 1, ‖F τ‖ ≤ M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) h)
    {w : ℝ → E} (hw : ∀ s, w s = F ((s / h : ℝ) : ℂ)) :
    DifferentiableAt ℝ w s ∧ DifferentiableAt ℝ (deriv w) s ∧
    ‖deriv w s‖ ≤ 64 * (n : ℝ) ^ 20 / ρ * h⁻¹ * M ∧
    ‖deriv (deriv w) s‖ ≤ 1200 * (n : ℝ) ^ 40 / ρ ^ 2 * (h⁻¹) ^ 2 * M := by
  have hw' : w = fun s : ℝ => F ((s / h : ℝ) : ℂ) := funext hw
  have hτ : s / h ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hh.le, (div_le_one hh).mpr hs.2⟩
  have hb := df_core hρ hρ1 hn hB hF hBd hBn hMn hM hτ
  have hop : DifferentiableOn ℂ F (ball ((s / h : ℝ) : ℂ) ρ) := (hF _ hτ).mono ball_subset_closedBall
  have hop2 : DifferentiableOn ℂ (deriv F) (ball ((s / h : ℝ) : ℂ) ρ) := hop.deriv isOpen_ball
  have hself : ((s / h : ℝ) : ℂ) ∈ ball ((s / h : ℝ) : ℂ) ρ := mem_ball_self hρ
  have hd2 : HasDerivAt (deriv F) (deriv (deriv F) ((s / h : ℝ) : ℂ)) ((s / h : ℝ) : ℂ) :=
    (hop2.differentiableAt (isOpen_ball.mem_nhds hself)).hasDerivAt
  have hcont : Continuous fun s : ℝ => ((s / h : ℝ) : ℂ) := by fun_prop
  have hev : ∀ᶠ u in nhds s, HasDerivAt w (((h⁻¹ : ℝ) : ℂ) • deriv F ((u / h : ℝ) : ℂ)) u := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hself)] with u hu
    rw [hw']
    exact df_real (hop.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
  have hd1 := hev.self_of_nhds
  have he : deriv w =ᶠ[nhds s] fun u => ((h⁻¹ : ℝ) : ℂ) • deriv F ((u / h : ℝ) : ℂ) :=
    hev.mono fun u hu => hu.deriv
  have hdd : HasDerivAt (deriv w) (((h⁻¹ : ℝ) : ℂ) • (((h⁻¹ : ℝ) : ℂ) • deriv (deriv F) ((s / h : ℝ) : ℂ))) s :=
    ((df_real hd2).const_smul ((h⁻¹ : ℝ) : ℂ)).congr_of_eventuallyEq he
  have hhn : ‖((h⁻¹ : ℝ) : ℂ)‖ = h⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  have hhi : 0 < h⁻¹ := inv_pos.mpr hh
  refine ⟨hd1.differentiableAt, hdd.differentiableAt, ?_, ?_⟩
  · rw [hd1.deriv, norm_smul, hhn]
    calc h⁻¹ * _ ≤ h⁻¹ * (64 * (n : ℝ) ^ 20 / ρ * M) := by gcongr; exact hb.1
      _ = _ := by ring
  · rw [hdd.deriv, norm_smul, norm_smul, hhn]
    calc h⁻¹ * (h⁻¹ * _) ≤ h⁻¹ * (h⁻¹ * (1200 * (n : ℝ) ^ 40 / ρ ^ 2 * M)) := by gcongr; exact hb.2
      _ = _ := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.df_arc
