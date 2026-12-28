import PaperVerify.IM8InSum

/-!
# lem:inner: assembly on the inner model

**`inner_core`**: `‖P̃‖_F = 1`, `|K_*(z,w)| ≤ e^{-cp}` (`z,w` both on the inner sphere, `|z-w| ≤ n^{-3}`),
`|aᵗP̃a| ≤ G₀4^{-l}|a|²` (`a` supported in degrees `≥ l`), and the scale conditions `InS` ⇒ contradiction.
-/

open MeasureTheory Metric Set Matrix
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

/-- Test matrix with only a `U×U` block. -/
def Np {n l0 : ℕ} (P : Matrix (WI n) (WI n) ℝ) : WI n ⊕ FM.JJ n l0 → WI n ⊕ FM.JJ n l0 → ℝ := Sum.elim (fun a => Sum.elim (fun b => P a b) fun _ => 0) fun _ _ => 0

theorem np_sum {n l0 : ℕ} (P : Matrix (WI n) (WI n) ℝ) (x y : WI n ⊕ FM.JJ n l0 → ℝ) :
    ∑ i, ∑ j, x i * Np P i j * y j = (fun a => x (Sum.inl a)) ⬝ᵥ (P *ᵥ fun b => y (Sum.inl b)) := by
  rw [Fintype.sum_sum_type, dotProduct]
  have h2 : ∀ i : FM.JJ n l0, ∑ j, x (Sum.inr i) * Np P (Sum.inr i) j * y j = 0 := fun i => Finset.sum_eq_zero fun j _ => by simp [Np]
  simp only [h2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sum_type, mulVec, dotProduct, Finset.mul_sum]
  simp only [Np, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem chord {n' e1 e2 : E3} (hFr : Fr n' e1 e2) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (s t : ℝ) :
    dist (r • (Real.cos (s + t) • n' + Real.sin (s + t) • e1)) (r • (Real.cos s • n' + Real.sin s • e1)) ≤ |t| := by
  erw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr0.le]
  have h1 : ‖Real.cos (s + t) • n' + Real.sin (s + t) • e1 - (Real.cos s • n' + Real.sin s • e1)‖ ≤ |t| := by
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg t) |>.2
    have e : Real.cos (s + t) • n' + Real.sin (s + t) • e1 - (Real.cos s • n' + Real.sin s • e1) = (Real.cos (s + t) - Real.cos s) • n' + (Real.sin (s + t) - Real.sin s) • e1 := by module
    have h11 := hFr.nn
    have h22 := hFr.h11
    have h12 := hFr.n1
    rw [e, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm n' e1, h11, h22, h12, sq_abs]
    have h3 := Real.one_sub_sq_div_two_le_cos (x := t)
    have h4 : Real.cos t = Real.cos (s + t) * Real.cos s + Real.sin (s + t) * Real.sin s := by
      rw [← Real.cos_sub]; congr 1; ring
    have h5 := Real.cos_sq_add_sin_sq (s + t)
    have h6 := Real.cos_sq_add_sin_sq s
    nlinarith
  calc _ ≤ 1 * |t| := by gcongr
    _ = |t| := one_mul _

namespace FM

theorem PhC_eq {n : ℕ} {P : Matrix (WI n) (WI n) ℝ} (c : WI n → ℤ → ℂ) (x y : ℝ) :
    PhC n (fun u v => ∑ a, ∑ b, c a u * (P a b : ℂ) * c b v) x y =
      ∑ a, ∑ b, (∑ u ∈ Finset.Icc (-(n : ℤ)) n, c a u * Complex.exp (Complex.I * u * x)) * (P a b : ℂ) * ∑ v ∈ Finset.Icc (-(n : ℤ)) n, c b v * Complex.exp (Complex.I * v * y) := by
  rw [PhC]
  have e : ∀ u v : ℤ, (∑ a, ∑ b, c a u * (P a b : ℂ) * c b v) * Complex.exp (Complex.I * (u * x + v * y)) =
      ∑ a, ∑ b, (c a u * Complex.exp (Complex.I * u * x)) * (P a b : ℂ) * (c b v * Complex.exp (Complex.I * v * y)) := by
    intro u v
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_add, Complex.exp_add, ← mul_assoc Complex.I, ← mul_assoc Complex.I]; ring
  simp_rw [e]
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]

theorem trunc_bd {n : ℕ} (hn : 1 ≤ n) {P : Matrix (WI n) (WI n) ℝ} (hP1 : ∀ a b, |P a b| ≤ 1) {x y : WI n → ℝ} {X Y : WI n → ℂ} {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) (he1 : e ≤ B)
    (hx : ∀ a, |x a| ≤ B) (hy : ∀ a, |y a| ≤ B) (hX : ∀ a, ‖(x a : ℂ) - X a‖ ≤ e) (hY : ∀ a, ‖(y a : ℂ) - Y a‖ ≤ e) :
    ‖((x ⬝ᵥ (P *ᵥ y) : ℝ) : ℂ) - ∑ a, ∑ b, X a * (P a b : ℂ) * Y b‖ ≤ 256 * (n : ℝ) ^ 8 * (3 * B * e) := by
  have e1 : ((x ⬝ᵥ (P *ᵥ y) : ℝ) : ℂ) = ∑ a, ∑ b, (x a : ℂ) * (P a b : ℂ) * (y b : ℂ) := by
    rw [dotProduct]; push_cast; refine Finset.sum_congr rfl fun a _ => ?_
    rw [mulVec, dotProduct]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [e1, ← Finset.sum_sub_distrib]
  have hcard := card_WI hn
  calc _ ≤ ∑ _a : WI n, ∑ _b : WI n, 3 * B * e := norm_sum_le_of_le _ fun a _ => by
        rw [← Finset.sum_sub_distrib]
        refine norm_sum_le_of_le _ fun b _ => ?_
        have hPab : ‖(P a b : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact hP1 a b
        have e2 : (x a : ℂ) * (P a b : ℂ) * (y b : ℂ) - X a * (P a b : ℂ) * Y b = ((x a : ℂ) - X a) * (P a b : ℂ) * (y b : ℂ) + X a * (P a b : ℂ) * ((y b : ℂ) - Y b) := by ring
        have h1 : ‖X a‖ ≤ 2 * B := by
          have := norm_sub_le (x a : ℂ) ((x a : ℂ) - X a)
          rw [sub_sub_cancel, Complex.norm_real] at this
          have := hx a; have := hX a; rw [Real.norm_eq_abs] at *; linarith
        have h2 : ‖(y b : ℂ)‖ ≤ B := by rw [Complex.norm_real]; exact hy b
        rw [e2]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        calc _ ≤ e * 1 * B + 2 * B * 1 * e := by have := hX a; have := hY b; gcongr
          _ = _ := by ring
    _ = (Fintype.card (WI n) : ℝ) * (Fintype.card (WI n) : ℝ) * (3 * B * e) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ (16 * (n : ℝ) ^ 4) * (16 * (n : ℝ) ^ 4) * (3 * B * e) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem inner_core (F : FM) (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : ∃ κ₀ ε₀ Cg : ℝ, 0 < κ₀ ∧ 0 < ε₀ ∧ 1 ≤ Cg ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (N J0 K : ℕ) (g p G0 : ℝ), InS κ n N J0 K g p → 0 ≤ G0 → Cg * (n : ℝ) ^ 10 * (G0 + 1) ≤ Real.exp g →
    ∀ (l0 : ℕ) (Kb : XR F.R →L[ℂ] XR F.R), KB F Kb → ‖Kb‖ ≤ ε₀ → ∀ P : Matrix (WI n) (WI n) ℝ, Pᵀ = P → fs P = 1 →
      (∀ (l : ℕ) (x : WI n → ℝ), (∀ i, (i.1 : ℕ) < l → x i = 0) → |x ⬝ᵥ (P *ᵥ x)| ≤ G0 * (1 / 4) ^ l * (x ⬝ᵥ x)) →
      ¬ ∀ z w : E3, ‖z‖ = F.R * (1 - 2 / n) → ‖w‖ = F.R * (1 - 2 / n) → dist z w ≤ (n : ℝ) ^ (-3 : ℤ) →
        |∑ i, ∑ j, F.TT n Kb Kb z i * Np (l0 := l0) P i j * F.TT n Kb Kb w j| ≤ Real.exp (-(c * p)) := by
  classical
  have hR := F.hR
  have hpi := Real.pi_pos
  obtain ⟨σ, C, hσ, hσ1, hC, HF⟩ := row_four hbR hR1
  obtain ⟨κT, ε₀, hκT, hε₀, HT⟩ := tr_low F hbR hR1
  obtain ⟨Ca, δa, hCa, -, -, HA⟩ := all_bds F hbR
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = min c σ / 2 := ⟨_, rfl⟩
  have hc20 : 0 < c2 := by rw [hc2]; positivity
  have hc2c : 2 * c2 ≤ c := by rw [hc2]; have := min_le_left c σ; linarith
  have hc2σ : 2 * c2 ≤ σ := by rw [hc2]; have := min_le_right c σ; linarith
  obtain ⟨κ₁, hκ₁, HC⟩ := circ_num hσ (by linarith) hc20 (by linarith : c2 ≤ 1)
  obtain ⟨A, hA⟩ : ∃ A, A = 768 * (Ca + C) ^ 2 + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; have : 0 ≤ (Ca + C) ^ 2 := by positivity
                         linarith
  have hC1 : 1 ≤ 1000 * C ^ 2 + 1 := by
    have : 0 ≤ C ^ 2 := by positivity
    linarith
  refine ⟨min κ₁ (c2 / 40), ε₀, 1000 * C ^ 2 + 1, by positivity, hε₀, hC1, fun κ hκ0 hκ => ?_⟩
  obtain ⟨n₁, H₁⟩ := HC κ hκ0 (hκ.trans (min_le_left _ _))
  have hκ2 : κ ≤ c2 / 40 := hκ.trans (min_le_right _ _)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (2 * A + 8 * Real.pi / κT + 8)
  refine ⟨max n₁ n₂, fun n hn N J0 K g p G0 hS hG0 hg l0 Kb hKb hKs P hP hP1 hdec hnear => ?_⟩
  have hnb : 2 * A + 8 * Real.pi / κT + 8 ≤ (n : ℝ) := hn₂.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hpos : 0 < 8 * Real.pi / κT := by positivity
  have hn8' : (8 : ℝ) ≤ n := by linarith
  have hn8 : 8 ≤ n := by exact_mod_cast hn8'
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
  -- scales
  have hN1 : 1 + Real.log n ≤ κ * N := by have := hS.n1; rwa [inv_mul_le_iff₀ hκ0] at this
  have hc2s : c2 ≤ 1 / 2 := by linarith
  have hκs : κ ≤ 1 / 80 := by linarith
  have hNp : 1 + Real.log n ≤ κ * p := by
    have h1 := hS.n3; have h2 := hS.n4; have h3 := hS.n5
    have hJ : (0 : ℝ) ≤ J0 := J0.cast_nonneg
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hNr : (0 : ℝ) ≤ N := N.cast_nonneg
    have a1 : (N : ℝ) ≤ J0 := by nlinarith
    have a2 : (J0 : ℝ) ≤ K := by nlinarith
    have a3 : κ * (N : ℝ) ≤ N := by nlinarith
    have hL1 : 1 ≤ Real.log n := by rw [Real.le_log_iff_exp_le hn0]; have := Real.exp_one_lt_d9; linarith
    have a4 : (K : ℝ) ≤ K * Real.log n := le_mul_of_one_le_right hK hL1
    linarith
  have hp40 : 40 * (1 + Real.log n) ≤ c2 * p := by
    have hp0 : 0 ≤ p := by by_contra h; push_neg at h; nlinarith
    have : 40 * κ * p ≤ c2 * p := by gcongr; linarith
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = F.R * (1 - 2 / (n : ℝ)) := ⟨_, rfl⟩
  have hx4 : 2 / (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hx0 : 0 < 2 / (n : ℝ) := by positivity
  have hr1 : F.R / 2 ≤ r := by rw [hr]; nlinarith
  have hr2 : r ≤ F.R := by rw [hr]; nlinarith
  have hr0 : 0 < r := by linarith
  obtain ⟨T, hT⟩ : ∃ T : E3 → WI n → ℝ, T = fun z a => F.TT n (l0 := l0) Kb Kb z (Sum.inl a) := ⟨_, rfl⟩
  have hnear' : ∀ z w : E3, ‖z‖ = r → ‖w‖ = r → dist z w ≤ (n : ℝ) ^ (-3 : ℤ) → |T z ⬝ᵥ (P *ᵥ T w)| ≤ Real.exp (-(c * p)) := fun z w hz hw hzw => by
    have := hnear z w (by rw [← hr]; exact hz) (by rw [← hr]; exact hw) hzw
    rw [np_sum] at this; rw [hT]; exact this
  have hPe : ∀ a b, |P a b| ≤ 1 := fun a b => by
    have h1 : P a b ^ 2 ≤ 1 := by
      rw [← hP1, fs]
      exact (Finset.single_le_sum (f := fun j => P a j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, P i j ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a))
    exact (sq_le_one_iff_abs_le_one _).mp h1
  have hTb : ∀ z, ‖z‖ = r → ∀ a, |T z a| ≤ Ca * (n : ℝ) ^ 12 := fun z hz a => by
    rw [hT]; exact (HA n l0 (by omega) Kb hKb).2.2.bt (Sum.inl a) z ⟨by rw [hz]; exact hr1, by rw [hz]; exact hr2⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (Ca + C) * (n : ℝ) ^ 12 := ⟨_, rfl⟩
  have hn12 : (1 : ℝ) ≤ (n : ℝ) ^ 12 := one_le_pow₀ hn1
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hTB : ∀ z, ‖z‖ = r → ∀ a, |T z a| ≤ B := fun z hz a => (hTb z hz a).trans (by rw [hB]; gcongr; linarith)
  obtain ⟨e, he⟩ : ∃ e, e = C * Real.exp (-(σ * n)) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have heB : e ≤ B := by
    rw [he, hB]
    calc C * Real.exp (-(σ * n)) ≤ C * 1 := by gcongr; rw [Real.exp_le_one_iff]; have : 0 ≤ σ * n := by positivity
                                               linarith
      _ ≤ (Ca + C) * (n : ℝ) ^ 12 := by rw [mul_one]; nlinarith
  -- truncation error
  have hpoly : 256 * (n : ℝ) ^ 8 * (3 * B * e) + Real.exp (-(c * p)) ≤ Real.exp (-(c2 * p)) := by
    have h1 : 256 * (n : ℝ) ^ 8 * (3 * B * e) ≤ (A - 1) * (n : ℝ) ^ 20 * Real.exp (-(2 * c2 * p)) := by
      have h2 : Real.exp (-(σ * n)) ≤ Real.exp (-(2 * c2 * p)) := by
        apply Real.exp_le_exp.mpr
        have hp0 : 0 ≤ p := by by_contra h; push_neg at h; nlinarith
        have : 2 * c2 * p ≤ σ * n := by have := hS.n6; gcongr
        linarith
      calc _ = 768 * ((Ca + C) * C) * (n : ℝ) ^ 20 * Real.exp (-(σ * n)) := by rw [hB, he]; ring
        _ ≤ 768 * ((Ca + C) * (Ca + C)) * (n : ℝ) ^ 20 * Real.exp (-(2 * c2 * p)) := by gcongr; linarith
        _ = _ := by rw [hA]; ring
    have h3 : Real.exp (-(c * p)) ≤ (n : ℝ) ^ 20 * Real.exp (-(2 * c2 * p)) := by
      have hp0 : 0 ≤ p := by by_contra h; push_neg at h; nlinarith
      calc Real.exp (-(c * p)) ≤ 1 * Real.exp (-(2 * c2 * p)) := by
            rw [one_mul]; apply Real.exp_le_exp.mpr; have : 2 * c2 * p ≤ c * p := by gcongr
            linarith
        _ ≤ _ := by gcongr; exact one_le_pow₀ hn1
    have h4 : A * (n : ℝ) ^ 20 ≤ Real.exp (c2 * p) := by
      calc A * (n : ℝ) ^ 20 ≤ n * (n : ℝ) ^ 20 := by gcongr; linarith
        _ = Real.exp (((21 : ℕ) : ℝ) * Real.log n) := by rw [Real.exp_nat_mul, Real.exp_log hn0]; ring
        _ ≤ _ := by apply Real.exp_le_exp.mpr; push_cast; linarith
    calc _ ≤ (A - 1) * (n : ℝ) ^ 20 * Real.exp (-(2 * c2 * p)) + (n : ℝ) ^ 20 * Real.exp (-(2 * c2 * p)) := add_le_add h1 h3
      _ = A * (n : ℝ) ^ 20 * Real.exp (-(2 * c2 * p)) := by ring
      _ ≤ Real.exp (c2 * p) * Real.exp (-(2 * c2 * p)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hnum : Real.exp (-(κ * N)) + Real.exp (-(c2 * p)) ≤ 1 / (n : ℝ) := by
    have h1 : Real.exp (-(κ * N)) ≤ 1 / 2 * (1 / n) := by
      calc _ ≤ Real.exp (-(1 + Real.log n)) := by apply Real.exp_le_exp.mpr; linarith
        _ = (Real.exp 1)⁻¹ * (1 / n) := by rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hn0, one_div]
        _ ≤ _ := by gcongr; rw [one_div]; apply inv_anti₀ (by norm_num); have := Real.exp_one_gt_d9; linarith
    have h2 : Real.exp (-(c2 * p)) ≤ 1 / 2 * (1 / n) := by
      calc _ ≤ Real.exp (-(1 + Real.log n)) := by apply Real.exp_le_exp.mpr; linarith
        _ = (Real.exp 1)⁻¹ * (1 / n) := by rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hn0, one_div]
        _ ≤ _ := by gcongr; rw [one_div]; apply inv_anti₀ (by norm_num); have := Real.exp_one_gt_d9; linarith
    linarith
  -- arbitrary pairs of points
  have hall : ∀ z w : E3, ‖z‖ = r → ‖w‖ = r → |T z ⬝ᵥ (P *ᵥ T w)| ≤ 1 / (n : ℝ) := by
    intro z w hz hw
    obtain ⟨n', e1, e2, hFr, hzn, θ, hθ, hwθ⟩ := exists_frame3 hr0 hz hw
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → E3, γ = fun θ => r • (Real.cos θ • n' + Real.sin θ • e1) := ⟨_, rfl⟩
    have hγn : ∀ θ, ‖γ θ‖ = r := fun θ => by rw [hγ]; exact gc_norm hFr hr0 θ
    choose cc c1' c2' c3' using fun a => HF n l0 (by omega) Kb hKb r n' e1 e2 hr1 hr2 hFr a
    have hpt : ∀ x y : ℝ, ‖((T (γ x) ⬝ᵥ (P *ᵥ T (γ y)) : ℝ) : ℂ) - PhC n (fun u v => ∑ a, ∑ b, cc a u * (P a b : ℂ) * cc b v) x y‖ ≤ 256 * (n : ℝ) ^ 8 * (3 * B * e) := by
      intro x y
      rw [PhC_eq]
      exact trunc_bd (by omega) hPe hB0 he0 heB (hTB _ (hγn x)) (hTB _ (hγn y)) (fun a => by rw [hT, hγ, he]; exact c3' a x) (fun a => by rw [hT, hγ, he]; exact c3' a y)
    have hv3 : (n : ℝ) ^ (-3 : ℤ) = ((n : ℝ) ^ 3)⁻¹ := by rw [_root_.zpow_neg]; norm_cast
    have hsmall : ∀ s t : ℝ, |t| ≤ ((n : ℝ) ^ 3)⁻¹ → ‖PhC n (fun u v => ∑ a, ∑ b, cc a u * (P a b : ℂ) * cc b v) (s + t) s‖ ≤ Real.exp (-(c2 * p)) := by
      intro s t ht
      have h1 := hnear' (γ (s + t)) (γ s) (hγn _) (hγn _) (by rw [hγ, hv3]; exact (chord hFr hr0 (by linarith) s t).trans ht)
      have h2 := hpt (s + t) s
      have h3 := norm_sub_le ((T (γ (s + t)) ⬝ᵥ (P *ᵥ T (γ s)) : ℝ) : ℂ) (((T (γ (s + t)) ⬝ᵥ (P *ᵥ T (γ s)) : ℝ) : ℂ) - PhC n (fun u v => ∑ a, ∑ b, cc a u * (P a b : ℂ) * cc b v) (s + t) s)
      rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs] at h3
      linarith
    have hk := k_bd (by omega) hP hPe hG0 hσ hσ1 hC hdec c1' c2'
    have hfin := H₁ n ((le_max_left _ _).trans hn) N J0 K g p (1000 * C ^ 2 * (n : ℝ) ^ 10 * (G0 + 1)) (Real.exp (-(c2 * p))) hS (by positivity) (by
        refine le_trans ?_ hg
        have : 0 ≤ (n : ℝ) ^ 10 * (G0 + 1) := by positivity
        nlinarith) (Real.exp_pos _).le le_rfl _ (fun u v _ _ => hk u v) hsmall θ (-θ) (by rw [abs_neg]; exact abs_le.mpr hθ)
    rw [add_neg_cancel] at hfin
    have h2 := hpt 0 θ
    have hz' : γ 0 = z := by erw [hγ]; dsimp only; erw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, ← hzn]
    have hw' : γ θ = w := by rw [hγ]; exact hwθ.symm
    rw [hz', hw'] at h2
    have h3 := norm_add_le (((T z ⬝ᵥ (P *ᵥ T w) : ℝ) : ℂ) - PhC n (fun u v => ∑ a, ∑ b, cc a u * (P a b : ℂ) * cc b v) 0 θ) (PhC n (fun u v => ∑ a, ∑ b, cc a u * (P a b : ℂ) * cc b v) 0 θ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h3
    have := Real.exp_pos (-(c * p))
    linarith
  -- trace
  have hrη : ∀ η : S2, ‖r • (η : E3)‖ = r := fun η => by rw [norm_smul, norm_S2, mul_one, Real.norm_of_nonneg hr0.le]
  have hlow := HT n l0 hn8 Kb hKb hKs
  rw [← hr] at hlow
  have hfin := hs_int (T := fun η : S2 => T (r • (η : E3))) (fun a => by rw [hT]; exact TT_cont (l0 := l0) hbR hKb hr1 hr2 (Sum.inl a)) hκT (by positivity : (0 : ℝ) ≤ 1 / n)
    (fun x => by rw [hT]; exact hlow x) P (fun η η' => hall _ _ (hrη η) (hrη η'))
  rw [hP1, mul_one] at hfin
  have h1 : 4 * Real.pi * (1 / n) < κT := by
    rw [mul_one_div, div_lt_iff₀ hn0]
    have h2 : 8 * Real.pi / κT ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ hκT] at h2; nlinarith
  have h2 : (4 * Real.pi * (1 / n)) ^ 2 < κT ^ 2 := by gcongr
  linarith

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.inner_core
