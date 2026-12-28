import PaperVerify.IM8TrGeo

/-!
# lem:trace, Step 1: values at net points of a small cap control the whole sphere

**`trace_sphere`**: `F` is holomorphic and `≤ e^P` in the complex `d`-tube of the real sphere of radius
`r ∈ [R/2,R]`; the net `𝒩` has covering radius `n^{-10}`; `|F| ≤ e^{-p₂₃}` at the net points within `Rn^{-3}/20`
of `x₀`; `K(1+P+log n) ≤ p₂ ≤ n`, `Kp₂ log n ≤ p₂₃`
⇒ `|F| ≤ e^{-cp₂}` on the whole sphere. The constants depend only on `R, d`.
-/

open Metric Set
open scoped RealInnerProductSpace

namespace PaperVerify.IM8

theorem st1_frac (D M X Y D' : ℝ) (m : ℕ) : D * M * X ^ (m + 1) / (Y ^ (m + 1) * D') = D / D' * M * (X / Y) ^ (m + 1) := by
  rw [div_pow]; ring

set_option maxHeartbeats 800000 in
/-- Numerical part. -/
theorem st1_num {P p2 p23 L n R r s ϱ D rs : ℝ} {m : ℕ} (hP : 0 ≤ P) (hL : L = Real.log n) (hn : 24 ≤ n) (hR : 0 < R) (hR1 : R ≤ 1)
    (hr1 : R / 2 ≤ r) (hr2 : r ≤ R) (hs : s = R * n ^ (-3 : ℤ) / 100) (hm : m = ⌈p2⌉₊) (hp2 : 0 ≤ p2)
    (hD : 0 < D) (hrs : 0 < rs) (hrsD : rs ≤ D / 32) (hrsϱ : 1000 * rs ≤ ϱ) (hrs1 : rs ≤ 1) (hϱ : 0 < ϱ) (hh : s / r ≤ rs)
    (h1 : 4 + P ≤ p2) (h2 : 12 * (p2 + 1) * L ≤ p23) (hL1 : 1 ≤ L) (hnR : 1 ≤ R * n) :
    (2 * Real.exp (-p23) + 9 * Real.exp P * (8 * s / ϱ) ^ (m + 1)) * (2 * Real.exp 1 * (rs + s / r) / (2 * (s / r))) ^ m +
      D * Real.exp P * (rs + s / r) ^ (m + 1) / ((D - s / r) ^ (m + 1) * (D - rs)) ≤ Real.exp (-(p2 / 2) + 1) := by
  have hn0 : 0 < n := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by rw [hs]; positivity
  set h := s / r with hhdef
  have hh0 : 0 < h := by positivity
  have hma : p2 ≤ m := by rw [hm]; exact Nat.le_ceil _
  have hmb : (m : ℝ) ≤ p2 + 1 := by rw [hm]; exact (Nat.ceil_lt_add_one hp2).le
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos (1 : ℝ)
  have hsr : s = h * r := by rw [hhdef, div_mul_cancel₀ _ hr0.ne']
  have he2 : (0.1353 : ℝ) ≤ Real.exp (-2) := by
    have e1 : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    rw [e1, le_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith
  -- base
  have b0 : 2 * Real.exp 1 * (rs + h) / (2 * h) ≤ 2 * Real.exp 1 * rs / h := by
    rw [div_le_div_iff₀ (by positivity) hh0]
    have : rs + h ≤ 2 * rs := by linarith
    calc 2 * Real.exp 1 * (rs + h) * h ≤ 2 * Real.exp 1 * (2 * rs) * h := by gcongr
      _ = _ := by ring
  have b1 : 2 * Real.exp 1 * rs / h ≤ n ^ 6 := by
    have e1 : (n ^ 3)⁻¹ = n ^ (-3 : ℤ) := by rw [zpow_neg]; norm_cast
    have e2 : h ≥ (n ^ 3)⁻¹ / 100 := by
      rw [ge_iff_le, hhdef, hs, ← e1, le_div_iff₀ hr0]
      have : (0 : ℝ) < (n ^ 3)⁻¹ := by positivity
      nlinarith
    rw [div_le_iff₀ hh0]
    calc 2 * Real.exp 1 * rs ≤ 6 * 1 := by gcongr; linarith
      _ ≤ n ^ 3 / 100 := by
          have : (24 : ℝ) ^ 3 ≤ n ^ 3 := by gcongr
          linarith
      _ = n ^ 6 * ((n ^ 3)⁻¹ / 100) := by field_simp
      _ ≤ n ^ 6 * h := by gcongr
  have hb0 : 0 ≤ 2 * Real.exp 1 * (rs + h) / (2 * h) := by positivity
  have hnL : n = Real.exp L := by rw [hL, Real.exp_log hn0]
  -- first term
  have t1 : 2 * Real.exp (-p23) * (2 * Real.exp 1 * (rs + h) / (2 * h)) ^ m ≤ 2 * Real.exp (-p2) := by
    have e1 : (2 * Real.exp 1 * (rs + h) / (2 * h)) ^ m ≤ Real.exp (6 * (p2 + 1) * L) := by
      calc _ ≤ (n ^ 6) ^ m := by gcongr; exact b0.trans b1
        _ = Real.exp (6 * m * L) := by
            rw [← pow_mul, hnL, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := by apply Real.exp_le_exp.mpr; gcongr
    calc _ ≤ 2 * Real.exp (-p23) * Real.exp (6 * (p2 + 1) * L) := by gcongr
      _ = 2 * Real.exp (-p23 + 6 * (p2 + 1) * L) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ _ := by gcongr; nlinarith
  -- second term
  have t2 : 9 * Real.exp P * (8 * s / ϱ) ^ (m + 1) * (2 * Real.exp 1 * (rs + h) / (2 * h)) ^ m ≤ 9 * Real.exp P * Real.exp (-(2 * p2)) := by
    have hsr' : s ≤ rs := by rw [hsr]; nlinarith
    have q1 : 8 * s / ϱ ≤ 1 := by rw [div_le_one hϱ]; linarith
    have q2 : 8 * s / ϱ * (2 * Real.exp 1 * rs / h) ≤ Real.exp (-2) := by
      have : 8 * s / ϱ * (2 * Real.exp 1 * rs / h) = 16 * Real.exp 1 * r * rs / ϱ := by rw [hsr]; field_simp; ring
      rw [this, div_le_iff₀ hϱ]
      calc 16 * Real.exp 1 * r * rs ≤ 16 * 2.72 * 1 * rs := by gcongr <;> linarith
        _ ≤ 0.1353 * (1000 * rs) := by nlinarith
        _ ≤ _ := by gcongr
    calc _ ≤ 9 * Real.exp P * (8 * s / ϱ) ^ m * (2 * Real.exp 1 * rs / h) ^ m := by
          gcongr ?_ * ?_
          · gcongr 9 * Real.exp P * ?_
            exact pow_le_pow_of_le_one (by positivity) q1 (Nat.le_succ _)
          · gcongr
      _ = 9 * Real.exp P * (8 * s / ϱ * (2 * Real.exp 1 * rs / h)) ^ m := by rw [mul_pow]; ring
      _ ≤ 9 * Real.exp P * Real.exp (-2) ^ m := by gcongr
      _ = 9 * Real.exp P * Real.exp (-(2 * m)) := by rw [← Real.exp_nat_mul]; congr 2; ring
      _ ≤ _ := by gcongr
  -- third term
  have t3 : D * Real.exp P * (rs + h) ^ (m + 1) / ((D - h) ^ (m + 1) * (D - rs)) ≤ 2 * Real.exp P * Real.exp (-(2 * p2)) := by
    rw [st1_frac]
    have q1 : D / (D - rs) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hDh : 0 < D - h := by linarith
    have q2 : (rs + h) / (D - h) ≤ Real.exp (-2) := by
      refine le_trans ?_ he2
      rw [div_le_iff₀ hDh]; nlinarith
    have q3 : ((rs + h) / (D - h)) ^ (m + 1) ≤ Real.exp (-(2 * p2)) := by
      calc _ ≤ Real.exp (-2) ^ (m + 1) := by gcongr
        _ = Real.exp (-(2 * (m + 1))) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := by gcongr; linarith
    have : 0 ≤ (rs + h) / (D - h) := by positivity
    gcongr
  have t4 : 11 * Real.exp P * Real.exp (-(2 * p2)) ≤ 11 * Real.exp (-4) * Real.exp (-p2) := by
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have t5 : 11 * Real.exp (-4) ≤ 1 := by
    have e1 : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by rw [← Real.exp_add]; norm_num
    have e2 : Real.exp (-2) ≤ 0.2 := by
      have e3 : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
      rw [e3, inv_le_comm₀ (by positivity) (by norm_num)]
      have := Real.exp_one_gt_d9; nlinarith
    rw [e1]; nlinarith [Real.exp_pos (-2)]
  have t6 := Real.exp_pos (-p2)
  have t7 : 3 * Real.exp (-p2) ≤ Real.exp (-(p2 / 2) + 1) := by
    have e1 : Real.exp (-(p2 / 2) + 1) = Real.exp (p2 / 2 + 1) * Real.exp (-p2) := by rw [← Real.exp_add]; congr 1; ring
    rw [e1]
    have := Real.add_one_le_exp (p2 / 2 + 1)
    gcongr; linarith
  rw [add_mul]
  nlinarith

/-- The net points give a bound on a small square. -/
theorem tr_grid {F : (Fin 3 → ℂ) → ℂ} {r d P ϱ s R v3 v10 mu : ℝ} {m : ℕ} {n' e1 e2 : E3} (hT : Tube F r d (Real.exp P)) (hFr : Fr n' e1 e2)
    (hr0 : 0 < r) (hϱ0 : 0 < ϱ) (hϱr : ϱ ≤ r / 4) (hϱd : 8 * ϱ ≤ d) (hs0 : 0 < s) (hsϱ : 4 * s ≤ ϱ) (hs : s = R * v3 / 100) (hRr : R / 2 ≤ r)
    (hR : 0 < R) (hv30 : 0 < v3) (hv31 : v3 ≤ 1) (hv100 : 0 < v10) (hv10s : v10 ≤ s) (hm1 : 1 ≤ m) (hδ : 16 * (m : ℝ) ^ 2 * (2 * (1 * v10)) ≤ 2 * s)
    (𝒩 : Set E3) (hN : ∀ w ∈ 𝒩, ‖w‖ = r) (hcov : ∀ x : E3, ‖x‖ = r → ∃ w ∈ 𝒩, dist w x ≤ v10)
    (hval : ∀ w ∈ 𝒩, dist w (r • n') ≤ R * v3 / 20 → ‖F fun i => (w i : ℂ)‖ ≤ mu) (G : ℂ → ℂ → ℂ) (hG : ∀ z y, G z y = F (Zp n' e1 e2 r z y)) :
    ∀ z ∈ sq (0 - s) (0 - s) (2 * s), ‖G z.1 z.2‖ ≤ 2 * mu + 9 * Real.exp P * (8 * s / ϱ) ^ (m + 1) := by
  have hGe : G = fun z y => F (Zp n' e1 e2 r z y) := by funext z y; exact hG z y
  obtain ⟨T1, T2⟩ := Gc_tube hT hFr hr0 hϱ0 hϱr hϱd
  have hsr : 4 * s ≤ r / 4 := hsϱ.trans hϱr
  have hroot : ∀ a b : ℝ, |a| ≤ s → |b| ≤ s → 0 ≤ r ^ 2 - a ^ 2 - b ^ 2 := by
    intro a b ha hb
    have h4 : a ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith [(abs_le.mp ha).1]) (abs_le.mp ha).2
    have h5 : b ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hb).1]) (abs_le.mp hb).2
    nlinarith
  have g1 : ‖e1‖ = 1 := by rw [norm_eq_sqrt_real_inner, hFr.h11, Real.sqrt_one]
  have g2 : ‖e2‖ = 1 := by rw [norm_eq_sqrt_real_inner, hFr.h22, Real.sqrt_one]
  have g3 : ‖n'‖ = 1 := by rw [norm_eq_sqrt_real_inner, hFr.nn, Real.sqrt_one]
  have hcent : ∀ a b : ℝ, |a| ≤ s → |b| ≤ s → dist (projChart (r • n') e1 e2 n' r (a, b)) (r • n') ≤ 4 * s := by
    intro a b ha hb
    have e : projChart (r • n') e1 e2 n' r (a, b) - r • n' = a • e1 + b • e2 + (Real.sqrt (r ^ 2 - a ^ 2 - b ^ 2) - r) • n' := by
      simp only [projChart]; abel
    have g4 := csq2_near hr0 (a : ℂ) (b : ℂ)
    rw [csq2_real (hroot a b ha hb), ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at g4
    have g5 : (|a| ^ 2 + |b| ^ 2) / r ≤ 2 * s := by
      rw [div_le_iff₀ hr0]
      have : |a| ^ 2 ≤ s ^ 2 := by gcongr
      have : |b| ^ 2 ≤ s ^ 2 := by gcongr
      nlinarith
    rw [dist_eq_norm, e]
    refine (norm_add_le _ _).trans ?_
    have g6 := norm_add_le (a • e1) (b • e2)
    rw [norm_smul, norm_smul, g1, g2, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at g6
    rw [norm_smul, g3, mul_one, Real.norm_eq_abs]
    linarith
  have hsqm : ∀ z ∈ sq (0 - s) (0 - s) (2 * s), |z.1| ≤ s ∧ |z.2| ≤ s := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [Set.mem_Icc] at ha hb
    exact ⟨abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩, abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  have h9 : R * v3 / 20 = 5 * s := by rw [hs]; ring
  have hsϱ' : s ≤ ϱ := by linarith
  refine eq_grid_sphere (G := G) (c1 := 0) (c2 := 0) (s := s) (ϱ := ϱ) (Mϱ := Real.exp P)
    (m := mu) (a := m) hm1 hs0 hsϱ
    (fun y hy => by rw [hGe]; exact T1 y (by rw [sub_zero] at hy; linarith)) (fun y hy => by rw [hGe]; exact T2 y (by rw [sub_zero] at hy; linarith))
    hFr.h11 hFr.h22 hFr.h12 (by rw [real_inner_comm]; exact hFr.h12) hFr.n1 hFr.n2 (c := r • n') (n := n') (r := r) (ε := v10)
    hv100.le hv10s {w | w ∈ 𝒩 ∧ dist w (r • n') ≤ R * v3 / 20} ?_ hδ ?_
  · intro z hz
    obtain ⟨ha, hb⟩ := hsqm z hz
    obtain ⟨w, hw, hwd⟩ := hcov _ (chart_norm hFr hr0 (hroot z.1 z.2 ha hb))
    refine ⟨w, ⟨hw, ?_⟩, hwd⟩
    have h7 := hcent z.1 z.2 ha hb
    have h8 := dist_triangle w (projChart (r • n') e1 e2 n' r (z.1, z.2)) (r • n')
    rw [h9]; linarith
  · rintro w ⟨hw, hwd⟩ -
    have h7 : dist w (r • n') ≤ r / 2 := by
      refine hwd.trans ?_
      rw [h9]; linarith
    obtain ⟨h8, h9'⟩ := chart_inv hFr hr0 (hN w hw) h7
    have h10 := Zp_real (n := n') (e1 := e1) (e2 := e2) (r := r) (x := (projInv (r • n') e1 e2 w).1) (y := (projInv (r • n') e1 e2 w).2) (by linarith)
    rw [hG, h10, ← h8]
    exact hval w hw hwd

theorem gc_real (n' e1 : E3) (r θ : ℝ) : gc (fun i => n' i) (fun i => e1 i) r θ =
    fun i => (((r • (Real.cos θ • n' + Real.sin θ • e1)) i : ℝ) : ℂ) := by
  funext i
  simp only [gc, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; push_cast; ring

theorem gc_norm {n' e1 e2 : E3} (hFr : Fr n' e1 e2) {r : ℝ} (hr0 : 0 < r) (θ : ℝ) : ‖r • (Real.cos θ • n' + Real.sin θ • e1)‖ = r := by
  have h1 : inner ℝ (Real.cos θ • n' + Real.sin θ • e1) (Real.cos θ • n' + Real.sin θ • e1) = (1 : ℝ) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hFr.h11, hFr.nn, hFr.n1,
      real_inner_comm n' e1]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h2 : ‖Real.cos θ • n' + Real.sin θ • e1‖ = 1 := by rw [norm_eq_sqrt_real_inner, h1, Real.sqrt_one]
  rw [norm_smul, h2, mul_one, Real.norm_eq_abs, abs_of_pos hr0]

/-- Strip extension along a great circle. -/
theorem tr_strip {F : (Fin 3 → ℂ) → ℂ} {r d P δ : ℝ} {n' e1 e2 : E3} (hT : Tube F r d (Real.exp P)) (hFr : Fr n' e1 e2)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδd : 16 * δ ≤ d) {z : ℂ} (hz : z ∈ nbhd (-Real.pi) Real.pi δ) :
    DifferentiableAt ℂ (fun θ => F (gc (fun i => n' i) (fun i => e1 i) r θ)) z ∧
      ‖F (gc (fun i => n' i) (fun i => e1 i) r z)‖ ≤ Real.exp P := by
  have hsup : ∀ v : E3, inner ℝ v v = (1 : ℝ) → ‖(fun i => v i : Fin 3 → ℝ)‖ ≤ 1 := fun v hv =>
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by have := comp_le hv i; rwa [Complex.norm_real] at this
  have hexpδ : |r| * (‖(fun i => n' i : Fin 3 → ℝ)‖ + ‖(fun i => e1 i : Fin 3 → ℝ)‖) * (Real.exp δ - 1) < d := by
    have g1 := hsup n' hFr.nn
    have g2 := hsup e1 hFr.h11
    have g3 : Real.exp δ - 1 ≤ 2 * δ := by
      have := Real.abs_exp_sub_one_le (x := δ) (by rw [abs_of_pos hδ0]; exact hδ1)
      rw [abs_of_pos hδ0] at this; exact (le_abs_self _).trans this
    have g4 : 0 ≤ Real.exp δ - 1 := by have := Real.add_one_le_exp δ; linarith
    calc _ ≤ 1 * (1 + 1) * (2 * δ) := by rw [abs_of_pos hr0]; gcongr
      _ < d := by linarith
  obtain ⟨x, -, hx⟩ := hz
  refine tube_to_strip (fun i => n' i) (fun i => e1 i) r (F := F) (d := d) (M := Real.exp P) (δ := δ) ?_ hexpδ ?_
  · rintro y ⟨t, ht⟩
    exact hT y ⟨_, gc_norm hFr hr0 t, by rw [← gc_real]; exact ht⟩
  · rw [dist_eq_norm] at hx
    have := Complex.abs_im_le_norm (z - x)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this; linarith

/-- Near the center the great circle agrees with the projection coordinates. -/
theorem tr_match (n' e1 e2 : E3) {r θ : ℝ} (hr0 : 0 < r) (hθ1 : |θ| ≤ 1) :
    gc (fun i => n' i) (fun i => e1 i) r θ = Zp n' e1 e2 r ((r : ℂ) * (Real.sin θ : ℂ)) 0 := by
  have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [(abs_le.mp hθ1).1, Real.pi_gt_three], by linarith [(abs_le.mp hθ1).2, Real.pi_gt_three]⟩
  have g1 : r ^ 2 - (r * Real.sin θ) ^ 2 - (0 : ℝ) ^ 2 = (r * Real.cos θ) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have g2 : csq2 r ((r * Real.sin θ : ℝ) : ℂ) ((0 : ℝ) : ℂ) = ((r * Real.cos θ : ℝ) : ℂ) := by
    rw [csq2_real (by rw [g1]; positivity), g1, Real.sqrt_sq (by positivity)]
  have e1' : (r : ℂ) * (Real.sin θ : ℂ) = ((r * Real.sin θ : ℝ) : ℂ) := by push_cast; ring
  have e2' : (0 : ℂ) = ((0 : ℝ) : ℂ) := by simp
  funext i
  rw [e1', e2', Zp, g2, gc_real]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **Step 1**. -/
theorem trace_sphere {R d : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hd : 0 < d) : ∃ (K c : ℝ) (n₀ : ℕ), 0 < K ∧ 0 < c ∧ ∀ n ≥ n₀,
    ∀ P p2 p23 : ℝ, 0 ≤ P → K * (1 + P + Real.log n) ≤ p2 → p2 ≤ n → K * p2 * Real.log n ≤ p23 →
    ∀ r : ℝ, R / 2 ≤ r → r ≤ R → ∀ F : (Fin 3 → ℂ) → ℂ, Tube F r d (Real.exp P) →
    ∀ 𝒩 : Set E3, (∀ w ∈ 𝒩, ‖w‖ = r) → (∀ x : E3, ‖x‖ = r → ∃ w ∈ 𝒩, dist w x ≤ (n : ℝ) ^ (-10 : ℤ)) →
    ∀ x0 : E3, ‖x0‖ = r → (∀ w ∈ 𝒩, dist w x0 ≤ R * (n : ℝ) ^ (-3 : ℤ) / 20 → ‖F fun i => (w i : ℂ)‖ ≤ Real.exp (-p23)) →
    ∀ x : E3, ‖x‖ = r → ‖F fun i => (x i : ℂ)‖ ≤ Real.exp (-(c * p2)) := by
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = min (d / 8) (R / 8) := ⟨_, rfl⟩
  have hϱ0 : 0 < ϱ := by rw [hϱ]; positivity
  have hϱd : 8 * ϱ ≤ d := by have : ϱ ≤ d / 8 := by rw [hϱ]; exact min_le_left _ _
                             linarith
  have hϱR : ϱ ≤ R / 8 := by rw [hϱ]; exact min_le_right _ _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (d / 16) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδd : 16 * δ ≤ d := by have : δ ≤ d / 16 := by rw [hδ]; exact min_le_right _ _
                              linarith
  obtain ⟨D, hD⟩ : ∃ D, D = δ / 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = min (D / 32) (ϱ / 1000) := ⟨_, rfl⟩
  have hrs0 : 0 < rs := by rw [hrs]; positivity
  have hrsD : rs ≤ D / 32 := by rw [hrs]; exact min_le_left _ _
  have hrsϱ : 1000 * rs ≤ ϱ := by have : rs ≤ ϱ / 1000 := by rw [hrs]; exact min_le_right _ _
                                  linarith
  have hrs1 : rs ≤ 1 := by linarith
  have hrsπ : rs ≤ Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨C, hC, β, hβ0, hβ1, H⟩ := trace_step1_circle hrs0 hrsπ hδ0
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max (max 24 (1 / rs)) (max (1000 / R) (Real.exp 1)))
  obtain ⟨lC, hlCd⟩ : ∃ lC, lC = |Real.log C| := ⟨_, rfl⟩
  have hlC0 : 0 ≤ lC := by rw [hlCd]; exact abs_nonneg _
  have hlC : Real.log C ≤ lC := by rw [hlCd]; exact le_abs_self _
  obtain ⟨K, hK⟩ : ∃ K, K = 100 + 8 / β * (lC + 2) := ⟨_, rfl⟩
  have hK100 : 100 ≤ K := by rw [hK]; have : 0 ≤ 8 / β * (lC + 2) := by positivity
                             linarith
  have hKβ : 8 * (lC + 2) ≤ β * K := by
    have e1 : β * (8 / β * (lC + 2)) = 8 * (lC + 2) := by field_simp
    have e2 : β * K = β * 100 + β * (8 / β * (lC + 2)) := by rw [hK]; ring
    linarith
  refine ⟨K, β / 4, n₁, by linarith, by positivity, ?_⟩
  intro n0 hn P p2 p23 hP h1 hp2n h2 r hr1 hr2 F hT 𝒩 hN hcov x0 hx0 hval x hx
  have hnn : max (max 24 (1 / rs)) (max (1000 / R) (Real.exp 1)) ≤ (n0 : ℝ) := hn₁.trans (by exact_mod_cast hn)
  obtain ⟨n, hnd⟩ : ∃ n : ℝ, n = (n0 : ℝ) := ⟨_, rfl⟩
  rw [← hnd] at h1 hp2n h2 hcov hval hnn
  have hn24 : 24 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hnn
  have hnrs : 1 ≤ rs * n := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans hnn
    rw [div_le_iff₀ hrs0] at this; linarith
  have hnR : 1000 ≤ R * n := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hnn
    rw [div_le_iff₀ hR] at this; linarith
  have hn0 : 0 < n := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log n := ⟨_, rfl⟩
  rw [← hL] at h1 h2
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hn0]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans hnn
  have hK0 : 0 < K := by linarith
  have hS1 : 1 ≤ 1 + P + L := by linarith
  have hp2a : K ≤ p2 := (le_mul_of_one_le_right hK0.le hS1).trans h1
  have hp20 : 0 ≤ p2 := by linarith
  have hr0 : 0 < r := by linarith
  have hrle1 : r ≤ 1 := by linarith
  obtain ⟨n', e1, e2, hFr, hx0n, θ, hθ, hxθ⟩ := exists_frame3 hr0 hx0 hx
  obtain ⟨v3, hv3⟩ : ∃ v3, v3 = n ^ (-3 : ℤ) := ⟨_, rfl⟩
  obtain ⟨v10, hv10⟩ : ∃ v10, v10 = n ^ (-10 : ℤ) := ⟨_, rfl⟩
  have h3 : 0 < v3 := by rw [hv3]; positivity
  have hv100 : 0 < v10 := by rw [hv10]; positivity
  have h3n : v3 * n ≤ 1 := by
    rw [hv3, ← zpow_add_one₀ hn0.ne']; exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have hv3n5 : v10 * n ^ 7 = v3 := by
    rw [hv10, hv3, ← zpow_natCast, ← zpow_add₀ hn0.ne']; norm_num
  obtain ⟨s, hs'⟩ : ∃ s, s = R * n ^ (-3 : ℤ) / 100 := ⟨_, rfl⟩
  have hs : s = R * v3 / 100 := by rw [hs', hv3]
  rw [← hv3] at hval
  rw [← hv10] at hcov
  have hs0 : 0 < s := by rw [hs]; positivity
  have h3rs : v3 ≤ rs := by
    calc v3 ≤ v3 * (rs * n) := le_mul_of_one_le_right h3.le hnrs
      _ = rs * (v3 * n) := by ring
      _ ≤ rs * 1 := by gcongr
      _ = rs := mul_one _
  have hsv : s ≤ v3 / 100 := by rw [hs]; have := mul_le_mul_of_nonneg_right hR1 h3.le; linarith
  have hsϱ : 4 * s ≤ ϱ := by linarith
  have hsr : s / r ≤ rs := by
    rw [div_le_iff₀ hr0, hs]
    have h4 : v3 * R ≤ rs * R := by gcongr
    have h5 : rs * (R / 2) ≤ rs * r := by gcongr
    have h6 : 0 ≤ rs * R := by positivity
    linarith
  have hh0 : 0 < s / r := by positivity
  have hϱr : ϱ ≤ r / 4 := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈p2⌉₊ := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hm2 : (m : ℝ) ≤ 2 * n := by rw [hm]; have := (Nat.ceil_lt_add_one hp20).le; linarith
  have hv10s : v10 ≤ s := by
    have h4 : (1 : ℝ) ≤ n ^ 6 := one_le_pow₀ (by linarith)
    rw [hs, ← hv3n5]
    calc v10 = v10 * 1 := (mul_one _).symm
      _ ≤ v10 * ((R * n) * n ^ 6 / 100) := by
          gcongr
          rw [le_div_iff₀ (by norm_num)]
          calc (1 : ℝ) * 100 ≤ 1000 * 1 := by norm_num
            _ ≤ R * n * n ^ 6 := by gcongr
      _ = _ := by ring
  have hδ2 : 16 * (m : ℝ) ^ 2 * (2 * (1 * v10)) ≤ 2 * s := by
    have h9 : (24 : ℝ) ^ 4 ≤ n ^ 4 := by gcongr
    calc 16 * (m : ℝ) ^ 2 * (2 * (1 * v10)) ≤ 16 * (2 * n) ^ 2 * (2 * (1 * v10)) := by gcongr
      _ = v10 * n ^ 2 * 128 := by ring
      _ ≤ v10 * n ^ 2 * ((R * n) * n ^ 4 / 50) := by
          gcongr
          rw [le_div_iff₀ (by norm_num)]
          calc (128 : ℝ) * 50 ≤ 1000 * 24 ^ 4 := by norm_num
            _ ≤ R * n * n ^ 4 := by gcongr
      _ = 2 * s := by rw [hs, ← hv3n5]; ring
  obtain ⟨G0, hG0⟩ : ∃ G0 : ℂ → ℂ → ℂ, ∀ z y, G0 z y = F (Zp n' e1 e2 r z y) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℂ → ℂ, ∀ t, F0 t = F (gc (fun i => n' i) (fun i => e1 i) r t) := ⟨_, fun _ => rfl⟩
  have hgrid := tr_grid hT hFr hr0 hϱ0 hϱr hϱd hs0 hsϱ hs hr1 hR h3 (by linarith) hv100 hv10s hm1 hδ2 𝒩 hN hcov
    (mu := Real.exp (-p23)) (fun w hw hwd => hval w hw (by rw [hx0n]; exact hwd)) G0 hG0
  obtain ⟨T1, T2⟩ := Gc_tube hT hFr hr0 hϱ0 hϱr hϱd
  have hGe : G0 = fun z y => F (Zp n' e1 e2 r z y) := by funext z y; exact hG0 z y
  have hFe : F0 = fun t => F (gc (fun i => n' i) (fun i => e1 i) r t) := funext hF0
  have k1 : ∀ y : ℝ, |y - 0| ≤ s → DifferentiableOn ℂ (fun z => G0 z y) (closedBall ((0 : ℝ) : ℂ) ϱ) ∧
      ∀ z ∈ closedBall ((0 : ℝ) : ℂ) ϱ, ‖G0 z y‖ ≤ Real.exp P := by
    intro y hy; rw [hGe]; exact T1 y (by rw [sub_zero] at hy; linarith)
  have k2 : ∀ y : ℝ, |y - 0| ≤ s → DifferentiableOn ℂ (fun w => G0 y w) (closedBall ((0 : ℝ) : ℂ) ϱ) ∧
      ∀ w ∈ closedBall ((0 : ℝ) : ℂ) ϱ, ‖G0 y w‖ ≤ Real.exp P := by
    intro y hy; rw [hGe]; exact T2 y (by rw [sub_zero] at hy; linarith)
  have k3 : DifferentiableOn ℂ F0 (nbhd (-Real.pi) Real.pi δ) := by
    intro z hz; rw [hFe]; exact (tr_strip hT hFr hr0 hrle1 hδ0 hδ1 hδd hz).1.differentiableWithinAt
  have k4 : ∀ z ∈ nbhd (-Real.pi) Real.pi δ, ‖F0 z‖ ≤ Real.exp P := by
    intro z hz; rw [hF0]; exact (tr_strip hT hFr hr0 hrle1 hδ0 hδ1 hδd hz).2
  have k5 : ∀ t : ℝ, |t| ≤ s / r → F0 t = G0 (r * Real.sin t) 0 := by
    intro t ht; rw [hF0, hG0, tr_match n' e1 e2 hr0 (by linarith)]
  have hfin := H G0 F0 s r ϱ (Real.exp P) (Real.exp (-p23)) (Real.exp P) D (s / r) m m hm1 hs0 hsϱ k1 k2 hgrid k3 k4 hr0 hm1 hh0 hsr
    (by linarith) (by linarith) (by rw [mul_div_cancel₀ _ hr0.ne']) k5 θ hθ
  rw [hF0, gc_real, ← hxθ] at hfin
  refine hfin.trans ?_
  have h4P : 4 + P ≤ p2 := by
    have := mul_le_mul_of_nonneg_right hK100 (by linarith : 0 ≤ 1 + P + L); linarith
  have hnum := st1_num (P := P) (p2 := p2) (p23 := p23) (L := L) (n := n) (R := R) (r := r) (s := s) (ϱ := ϱ) (D := D) (rs := rs) (m := m)
    hP hL hn24 hR hR1 hr1 hr2 hs' hm hp20 hD0 hrs0 hrsD hrsϱ hrs1 hϱ0 hsr h4P (by
      refine le_trans ?_ h2
      have h4 : 12 * (p2 + 1) ≤ K * p2 := by
        calc 12 * (p2 + 1) ≤ 100 * p2 := by linarith
          _ ≤ K * p2 := by gcongr
      gcongr) hL1 (by linarith)
  have hβp : 8 * (lC + 2) * (1 + P + L) ≤ β * p2 := by
    calc _ ≤ β * K * (1 + P + L) := by gcongr
      _ = β * (K * (1 + P + L)) := by ring
      _ ≤ _ := by gcongr
  have hbase : 0 ≤ (2 * Real.exp (-p23) + 9 * Real.exp P * (8 * s / ϱ) ^ (m + 1)) * (2 * Real.exp 1 * (rs + s / r) / (2 * (s / r))) ^ m +
      D * Real.exp P * (rs + s / r) ^ (m + 1) / ((D - s / r) ^ (m + 1) * (D - rs)) := by
    have : 0 ≤ D - s / r := by linarith
    have : 0 ≤ D - rs := by linarith
    positivity
  have hpow := Real.rpow_le_rpow hbase hnum hβ0.le
  have hCe : 0 ≤ C * Real.exp P ^ (1 - β) := by positivity
  calc _ ≤ C * Real.exp P ^ (1 - β) * (Real.exp (-(p2 / 2) + 1)) ^ β := mul_le_mul_of_nonneg_left hpow hCe
    _ = Real.exp (Real.log C + P * (1 - β) + (-(p2 / 2) + 1) * β) := by
        rw [Real.exp_add (Real.log C + P * (1 - β)), Real.exp_add (Real.log C), Real.exp_log hC, Real.exp_mul P, Real.exp_mul (-(p2 / 2) + 1)]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have q1 : 0 ≤ lC * P := by positivity
        have q2 : 0 ≤ lC * L := by positivity
        have q3 : 0 ≤ P * β := by positivity
        linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.trace_sphere
