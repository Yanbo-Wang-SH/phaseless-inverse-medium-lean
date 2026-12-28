import PaperVerify.IM8InSep
import PaperVerify.IM8Nodal
import PaperVerify.IM8Prop

/-!
# lem:inner, Steps 2–3: kernels on the circle

`Φ(s,t) = Σ_{u,v} k_{uv}e^{i(us+vt)}`, `|u|,|v| ≤ M`, `|k_{uv}| ≤ Ge^{-2σ min(|u|,|v|)}`,
`|Φ(s,t)| ≤ ε` (for `|s-t| ≤ h`).
* `mom_small`: a bound on a small interval ⇒ moments at 0 (interpolation + Fourier coefficients);
* `psi_small`: `|Ψ_j(t)| ≤ ε`;
* **`circ_sep`**: an explicit bound showing that `Φ` is small everywhere.
-/

open Polynomial Finset MeasureTheory

namespace PaperVerify.IM8

theorem orth_exp (m : ℤ) : ∫ s in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * m * s) = if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases h : m = 0
  · subst h; simp
  · rw [ite_eq_right h]
    have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * m * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩
    rw [this]; simp

/-- Polynomial coefficients. -/
theorem coeff_circle (p : ℂ[X]) {h B : ℝ} (hh : 0 < h) (hB : ∀ x : ℂ, ‖x‖ = h → ‖p.eval x‖ ≤ B) (α : ℕ) : ‖p.coeff α‖ * h ^ α ≤ B := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn, hα⟩ : ∃ n, p.natDegree < n ∧ α < n := ⟨max p.natDegree α + 1, by omega, by omega⟩
  have hx : ∀ s : ℝ, ‖(h : ℂ) * Complex.exp (Complex.I * s)‖ = h := fun s => by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have key : ∫ s in (0 : ℝ)..2 * Real.pi, p.eval ((h : ℂ) * Complex.exp (Complex.I * s)) * Complex.exp (-(Complex.I * α * s)) = 2 * Real.pi * (p.coeff α * (h : ℂ) ^ α) := by
    have e : ∀ s : ℝ, p.eval ((h : ℂ) * Complex.exp (Complex.I * s)) * Complex.exp (-(Complex.I * α * s)) =
        ∑ k ∈ range n, p.coeff k * (h : ℂ) ^ k * Complex.exp (Complex.I * (((k : ℤ) - (α : ℤ) : ℤ) : ℂ) * s) := by
      intro s
      rw [eval_eq_sum_range' hn, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum fun k _ => (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp_rw [intervalIntegral.integral_const_mul, orth_exp]
    rw [Finset.sum_eq_single α]
    · rw [ite_eq_left (by simp)]; ring
    · intro k _ hk; rw [ite_eq_right (by intro h; apply hk; omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hα) h
  have h2 : ‖∫ s in (0 : ℝ)..2 * Real.pi, p.eval ((h : ℂ) * Complex.exp (Complex.I * s)) * Complex.exp (-(Complex.I * α * s))‖ ≤ B * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
    have h3 : ‖Complex.exp (-(Complex.I * α * s))‖ = 1 := by
      rw [show -(Complex.I * (α : ℂ) * s) = ((-(α * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h3, mul_one]; exact hB _ (hx s)
  rw [key, sub_zero, abs_of_pos (by positivity), norm_mul (2 * Real.pi : ℂ), norm_mul (p.coeff α), norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le] at h2
  have h4 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [h4] at h2
  exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * Real.pi)

/-- A polynomial of degree `m` that is `≤ η` on `[-h,h]` is `≤ η(2e)^m` on `|x| = h`. -/
theorem poly_disc (p : ℂ[X]) {m : ℕ} (hm : 1 ≤ m) (hp : p.natDegree ≤ m) {h η : ℝ} (hh : 0 < h) (hη : ∀ t : ℝ, |t| ≤ h → ‖p.eval (t : ℂ)‖ ≤ η) {x : ℂ} (hx : ‖x‖ = h) :
    ‖p.eval x‖ ≤ η * (2 * Real.exp 1) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- nodes `-h + 2h j/m`
  have hnode : ∀ j ∈ range (m + 1), ∃ t : ℝ, |t| ≤ h ∧ eqNode (-h) (2 * h) m j = (t : ℂ) := by
    intro j hj
    have hj' : j ≤ m := by have := Finset.mem_range.mp hj; omega
    have hjm : (j : ℝ) / m ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast hj')
    have hj0 : 0 ≤ (j : ℝ) / m := by positivity
    refine ⟨-h + 2 * h * (j / m), abs_le.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [eqNode]; push_cast; ring
  have hinj : Set.InjOn (eqNode (-h) (2 * h) m) (range (m + 1) : Set ℕ) := by
    intro i _ j _ hij
    simp only [eqNode] at hij
    have h1 : (-h) + i * (2 * h / m) = (-h) + j * (2 * h / m) := Complex.ofReal_injective hij
    have h2 : (0 : ℝ) < 2 * h / m := by positivity
    exact_mod_cast mul_right_cancel₀ h2.ne' (add_left_cancel h1)
  have e : p = Lagrange.interpolate (range (m + 1)) (eqNode (-h) (2 * h) m) fun j => p.eval (eqNode (-h) (2 * h) m j) :=
    Lagrange.eq_interpolate_of_eval_eq _ hinj (by
      rw [Finset.card_range]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega : p.natDegree < m + 1))) fun j _ => rfl
  have h1 := interpolate_bound hm (-h) (by positivity : 0 < 2 * h) (x := x) (A := 2 * h) (fun j hj => by
    obtain ⟨t, ht, he⟩ := hnode j hj
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [hx, Complex.norm_real, Real.norm_eq_abs]; linarith) (fun j => p.eval (eqNode (-h) (2 * h) m j)) (lam := η) (fun j hj => by
    obtain ⟨t, ht, he⟩ := hnode j hj
    rw [he]; exact hη t ht)
  rw [← e] at h1
  refine h1.trans (le_of_eq ?_)
  congr 2; field_simp

/-- **Bound for the moments**. -/
theorem mom_small {S : Finset ℤ} {c : ℤ → ℂ} {M : ℕ} (hS : ∀ u ∈ S, |(u : ℝ)| ≤ M) {G h ε : ℝ} (hc : ∀ u ∈ S, ‖c u‖ ≤ G) (hG : 0 ≤ G) (hh : 0 < h) (hhM : h * M ≤ 1 / 2)
    (hε : ∀ t : ℝ, |t| ≤ h → ‖∑ u ∈ S, c u * Complex.exp (Complex.I * u * t)‖ ≤ ε) {m : ℕ} (hm : 1 ≤ m) {α : ℕ} (hα : α ≤ m) :
    ‖∑ u ∈ S, c u * (u : ℂ) ^ α‖ ≤ α.factorial * ((h ^ α)⁻¹ * ((2 * Real.exp 1) ^ m * (ε + S.card * (G * (2 * (h * M) ^ (m + 1)))))) := by
  obtain ⟨p, hp⟩ : ∃ p : ℂ[X], p = ∑ k ∈ range (m + 1), monomial k (Complex.I ^ k / k.factorial * ∑ u ∈ S, c u * (u : ℂ) ^ k) := ⟨_, rfl⟩
  have hev : ∀ x : ℂ, p.eval x = ∑ u ∈ S, c u * ∑ k ∈ range (m + 1), (Complex.I * u * x) ^ k / k.factorial := by
    intro x
    rw [hp, eval_finsetSum]
    simp only [eval_monomial, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => by rw [mul_pow, mul_pow]; ring
  have hdeg : p.natDegree ≤ m := by
    rw [hp]; exact natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hk; omega)
  have hco : p.coeff α = Complex.I ^ α / α.factorial * ∑ u ∈ S, c u * (u : ℂ) ^ α := by
    rw [hp, finsetSum_coeff, Finset.sum_eq_single α]
    · exact coeff_monomial_same _ _
    · intro k _ hk; simp [coeff_monomial, hk]
    · intro h'; exact absurd (Finset.mem_range.mpr (by omega)) h'
  obtain ⟨η, hη⟩ : ∃ η, η = ε + S.card * (G * (2 * (h * M) ^ (m + 1))) := ⟨_, rfl⟩
  have hreal : ∀ t : ℝ, |t| ≤ h → ‖p.eval (t : ℂ)‖ ≤ η := by
    intro t ht
    have e : p.eval (t : ℂ) = ∑ u ∈ S, c u * Complex.exp (Complex.I * u * t) - ∑ u ∈ S, c u * (Complex.exp (Complex.I * u * t) - ∑ k ∈ range (m + 1), (Complex.I * u * t) ^ k / k.factorial) := by
      rw [hev, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    rw [e, hη]
    refine (norm_sub_le _ _).trans (add_le_add (hε t ht) ?_)
    refine (norm_sum_le_of_le _ fun u hu => ?_).trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    rw [norm_mul]
    have h1 := exp_tail (Complex.I * u * t) (m + 1)
    have hn : ‖Complex.I * (u : ℂ) * t‖ ≤ h * M := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul ht (hS u hu) (abs_nonneg _) hh.le
    have h2 : ‖Complex.I * (u : ℂ) * t‖ ^ (m + 1) / (m + 1).factorial * Real.exp ‖Complex.I * (u : ℂ) * t‖ ≤ 2 * (h * M) ^ (m + 1) := by
      have hf : (1 : ℝ) ≤ (m + 1).factorial := by exact_mod_cast Nat.factorial_pos _
      have h3 : Real.exp ‖Complex.I * (u : ℂ) * t‖ ≤ 2 := by
        calc _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (hn.trans hhM)
          _ ≤ 2 := by
            have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have h5 := Real.exp_one_lt_d9
            have h6 := Real.exp_pos (1 / 2)
            nlinarith
      have h7 : 0 ≤ h * M := by positivity
      calc _ ≤ (h * M) ^ (m + 1) / 1 * 2 := by gcongr
        _ = _ := by ring
    exact mul_le_mul (hc u hu) (h1.trans h2) (norm_nonneg _) hG
  have h8 := coeff_circle p hh (fun x hx => poly_disc p hm hdeg hh hreal hx) α
  have hf : (0 : ℝ) < α.factorial := by exact_mod_cast α.factorial_pos
  rw [hco, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast] at h8
  have hha : 0 < h ^ α := by positivity
  rw [← hη]
  have h9 : ‖∑ u ∈ S, c u * (u : ℂ) ^ α‖ = α.factorial * ((h ^ α)⁻¹ * (1 / α.factorial * ‖∑ u ∈ S, c u * (u : ℂ) ^ α‖ * h ^ α)) := by field_simp
  rw [h9]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h8.trans (le_of_eq (mul_comm _ _))) (by positivity)) (by positivity)

/-- The part with carrier frequency `j`. -/
noncomputable def psJ (M : ℕ) (k : ℤ → ℤ → ℂ) (j : ℤ) (t : ℝ) : ℂ := ∑ u ∈ Finset.Icc (-(M : ℤ)) M, (if |j - u| ≤ M then k u (j - u) else 0) * Complex.exp (Complex.I * u * t)
noncomputable def PhC (M : ℕ) (k : ℤ → ℤ → ℂ) (s t : ℝ) : ℂ := ∑ u ∈ Finset.Icc (-(M : ℤ)) M, ∑ v ∈ Finset.Icc (-(M : ℤ)) M, k u v * Complex.exp (Complex.I * (u * s + v * t))

theorem Ph_psi (M : ℕ) (k : ℤ → ℤ → ℂ) (s t : ℝ) : PhC M k (s + t) s = ∑ j ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M), Complex.exp (Complex.I * j * s) * psJ M k j t := by
  simp_rw [psJ, Finset.mul_sum]
  rw [Finset.sum_comm, PhC]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_Icc.mp hu
  have e : ∀ j : ℤ, Complex.exp (Complex.I * j * s) * ((if |j - u| ≤ M then k u (j - u) else 0) * Complex.exp (Complex.I * u * t)) =
      if |j - u| ≤ M then k u (j - u) * Complex.exp (Complex.I * (u * ((s + t : ℝ) : ℂ) + ((j - u : ℤ) : ℂ) * s)) else 0 := by
    intro j
    split_ifs
    · rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    · ring
  simp_rw [e]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun v => v + u) (fun j => j - u) (fun v hv => ?_) (fun j hj => ?_) (fun v _ => by ring) (fun j _ => by ring) (fun v _ => ?_)
  · have := Finset.mem_Icc.mp hv
    rw [Finset.mem_filter, Finset.mem_Icc, add_sub_cancel_right, abs_le]; constructor <;> constructor <;> omega
  · have h1 := (Finset.mem_filter.mp hj).2
    rw [abs_le] at h1; rw [Finset.mem_Icc]; exact h1
  · rw [add_sub_cancel_right]

/-- `|Ψ_j(t)| ≤ sup_s|Φ(s+t,s)|`. -/
theorem psi_small {M : ℕ} {k : ℤ → ℤ → ℂ} {t ε : ℝ} (h : ∀ s : ℝ, ‖PhC M k (s + t) s‖ ≤ ε) {j : ℤ} (hj : j ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M)) : ‖psJ M k j t‖ ≤ ε := by
  have hpi := Real.pi_pos
  have key : ∫ s in (0 : ℝ)..2 * Real.pi, PhC M k (s + t) s * Complex.exp (-(Complex.I * j * s)) = 2 * Real.pi * psJ M k j t := by
    have e : ∀ s : ℝ, PhC M k (s + t) s * Complex.exp (-(Complex.I * j * s)) = ∑ i ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M), psJ M k i t * Complex.exp (Complex.I * ((i - j : ℤ) : ℂ) * s) := by
      intro s
      rw [Ph_psi, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_right_comm, ← Complex.exp_add, mul_comm]; congr 2; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum fun i _ => (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp_rw [intervalIntegral.integral_const_mul, orth_exp]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (by simp)]; ring
    · intro i _ hi; rw [ite_eq_right (by omega), mul_zero]
    · intro h'; exact absurd hj h'
  have h2 : ‖∫ s in (0 : ℝ)..2 * Real.pi, PhC M k (s + t) s * Complex.exp (-(Complex.I * j * s))‖ ≤ ε * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
    have h3 : ‖Complex.exp (-(Complex.I * j * s))‖ = 1 := by
      rw [show -(Complex.I * (j : ℂ) * s) = ((-(j * s) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h3, mul_one]; exact h s
  have h4 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [key, norm_mul, h4, sub_zero, abs_of_pos (by positivity)] at h2
  exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * Real.pi)

/-- Propagation from a fixed small interval to `[-π,π]`. -/
theorem env_prop {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ (S : Finset ℤ) (a : ℤ → ℂ) (G E : ℝ), 0 ≤ G →
    (∀ u ∈ S, ‖a u‖ ≤ G * Real.exp (-(2 * σ * |(u : ℝ)|))) → (∀ t : ℝ, |t| ≤ σ / 4 → ‖∑ u ∈ S, a u * Complex.exp (Complex.I * u * t)‖ ≤ E) →
    ∀ t : ℝ, |t| ≤ Real.pi → ‖∑ u ∈ S, a u * Complex.exp (Complex.I * u * t)‖ ≤ C * (G * gammaSum σ) ^ (1 - β) * E ^ β := by
  have hpi := Real.pi_gt_three
  obtain ⟨C, hC, β, hβ, hβ1, H⟩ := lem_prop (A := -Real.pi) (B := Real.pi) (a := -(σ / 4)) (b := σ / 4) (ρ := σ) (by linarith) (by linarith) (by linarith) hσ
  refine ⟨C, hC, β, hβ, hβ1, fun S a G E hG ha hE t ht => ?_⟩
  refine H (fun z => ∑ u ∈ S, a u * Complex.exp (Complex.I * u * z)) (G * gammaSum σ) E ?_ (fun z hz => ?_) (fun x hx => hE x (abs_le.mpr hx)) t (abs_le.mp ht)
  · exact (Differentiable.fun_sum fun u _ => by fun_prop : Differentiable ℂ fun z => ∑ u ∈ S, a u * Complex.exp (Complex.I * u * z)).differentiableOn
  · obtain ⟨x, -, hx⟩ := hz
    have him : |z.im| ≤ σ := by
      have h1 : z.im = (z - (x : ℂ)).im := by simp
      rw [h1]; refine (Complex.abs_im_le_norm _).trans ?_
      rw [← dist_eq_norm]; exact hx.le
    have h2 := envelope_bound S 0 a (C := G) (c := 2 * σ) (δ := σ) hG (by linarith) (fun u hu => by
      refine (ha u hu).trans (le_of_eq ?_); rw [sub_zero, neg_mul]) him
    have h3 : 2 * σ - σ = σ := by ring
    rw [h3] at h2
    simp only [Int.cast_zero, sub_zero] at h2
    exact h2

set_option maxHeartbeats 800000 in
/-- **The kernel on the circle is small everywhere**. -/
theorem circ_sep {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ (M : ℕ) (k : ℤ → ℤ → ℂ) (G ε h : ℝ), 0 ≤ G → 0 ≤ ε → 0 < h → h ≤ 1 → h * M ≤ 1 / 2 →
    (∀ u v : ℤ, |u| ≤ M → |v| ≤ M → ‖k u v‖ ≤ G * Real.exp (-(2 * σ * min |(u : ℝ)| |(v : ℝ)|))) →
    (∀ s t : ℝ, |t| ≤ h → ‖PhC M k (s + t) s‖ ≤ ε) → ∀ (N J0 K m : ℕ), 1 ≤ N → N ≤ J0 → 3 * N ≤ m → K ≤ m → 1 ≤ m →
    ∀ (δ E1 E2 : ℝ), δ = (2 * Real.exp 1) ^ m * (ε + (2 * M + 1) * (G * (2 * (h * M) ^ (m + 1)))) →
      E1 = 2 * (9 ^ N * ((1 + 2 * (M : ℝ)) ^ (3 * N) * ((3 * N).factorial * ((h ^ (3 * N))⁻¹ * δ))) +
        4 * G * gammaSum σ * (7200 * Real.exp 1 * σ⁻¹ ^ 5) ^ N * (N / (J0 : ℝ)) ^ (N - N / 2)) + G * gammaSum σ * (1 / 2) ^ (N / 2 + 1) →
      E2 = 2 * ((h ^ K)⁻¹ * δ) + G * Real.exp (2 * σ * J0) * gammaSum σ * (1 / 2) ^ K →
      ∀ s t : ℝ, |t| ≤ Real.pi → ‖PhC M k (s + t) s‖ ≤ (4 * M + 1) *
        (2 * (C * (G * gammaSum σ) ^ (1 - β) * E1 ^ β) + C * (G * Real.exp (2 * σ * J0) * gammaSum σ) ^ (1 - β) * E2 ^ β) := by
  obtain ⟨C, hC, β, hβ, hβ1, HP⟩ := env_prop hσ hσ1
  refine ⟨C, hC, β, hβ, hβ1, fun M k G ε h hG hε hh hh1 hhM hk hs N J0 K m hN hNJ h3N hKm hm δ E1 E2 hδ hE1 hE2 s t ht => ?_⟩
  have hΓ := gammaSum_nonneg σ
  have hσi : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hE10 : 0 ≤ E1 := by rw [hE1]; positivity
  have hE20 : 0 ≤ E2 := by rw [hE2]; positivity
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, S = Finset.Icc (-(M : ℤ)) M := ⟨_, rfl⟩
  have hSm : ∀ u, u ∈ S ↔ |u| ≤ (M : ℤ) := fun u => by rw [hS, Finset.mem_Icc, abs_le]
  have hSr : ∀ u ∈ S, |(u : ℝ)| ≤ M := fun u hu => by have := (hSm u).mp hu; exact_mod_cast this
  have hSc : (S.card : ℝ) = 2 * M + 1 := by
    rw [hS, Int.card_Icc]
    have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; push_cast; ring
  have one : ∀ j ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M), ‖psJ M k j t‖ ≤
      2 * (C * (G * gammaSum σ) ^ (1 - β) * E1 ^ β) + C * (G * Real.exp (2 * σ * J0) * gammaSum σ) ^ (1 - β) * E2 ^ β := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, ∀ u, c u = if |j - u| ≤ M then k u (j - u) else 0 := ⟨_, fun _ => rfl⟩
    have hps : ∀ t : ℝ, psJ M k j t = ∑ u ∈ S, c u * Complex.exp (Complex.I * u * t) := fun t => by
      rw [psJ, hS]; exact Finset.sum_congr rfl fun u _ => by rw [hc]
    have hcb : ∀ u ∈ S, ‖c u‖ ≤ G * Real.exp (-(2 * σ * min |(u : ℝ)| |((j - u : ℤ) : ℝ)|)) := by
      intro u hu
      rw [hc]; split_ifs with h1
      · exact hk u (j - u) ((hSm u).mp hu) h1
      · rw [norm_zero]; positivity
    have hcG : ∀ u ∈ S, ‖c u‖ ≤ G := fun u hu => (hcb u hu).trans (by
      have : Real.exp (-(2 * σ * min |(u : ℝ)| |((j - u : ℤ) : ℝ)|)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have : 0 ≤ min |(u : ℝ)| |((j - u : ℤ) : ℝ)| := le_min (abs_nonneg _) (abs_nonneg _)
        have : 0 ≤ 2 * σ * min |(u : ℝ)| |((j - u : ℤ) : ℝ)| := by positivity
        linarith
      calc _ ≤ G * 1 := by gcongr
        _ = G := mul_one _)
    have hsm : ∀ t : ℝ, |t| ≤ h → ‖∑ u ∈ S, c u * Complex.exp (Complex.I * u * t)‖ ≤ ε := fun t ht => by
      rw [← hps]; exact psi_small (fun s => hs s t ht) hj
    have mom : ∀ α ≤ m, ‖∑ u ∈ S, c u * (u : ℂ) ^ α‖ ≤ α.factorial * ((h ^ α)⁻¹ * δ) := fun α hα => by
      have := mom_small hSr hcG hG hh hhM hsm hm hα
      rwa [hSc, ← hδ] at this
    have p1 : 0 ≤ C * (G * gammaSum σ) ^ (1 - β) * E1 ^ β := by positivity
    have p2 : 0 ≤ C * (G * Real.exp (2 * σ * J0) * gammaSum σ) ^ (1 - β) * E2 ^ β := by positivity
    rw [hps]
    rcases le_or_gt |(j : ℝ)| J0 with hjs | hjl
    · -- small carrier frequency
      have ha : ∀ u ∈ S, ‖c u‖ ≤ G * Real.exp (2 * σ * J0) * Real.exp (-(2 * σ * |(u : ℝ)|)) := by
        intro u hu
        refine (hcb u hu).trans ?_
        rw [mul_assoc G, ← Real.exp_add]
        gcongr G * Real.exp ?_
        have h1 : |(u : ℝ)| - J0 ≤ min |(u : ℝ)| |((j - u : ℤ) : ℝ)| := by
          refine le_min (by have : (0 : ℝ) ≤ J0 := J0.cast_nonneg
                            linarith) ?_
          push_cast
          have h2 := abs_sub_abs_le_abs_sub (u : ℝ) (j : ℝ)
          rw [abs_sub_comm (j : ℝ)]; linarith
        nlinarith
      have h1 : ∀ t : ℝ, |t| ≤ σ / 4 → ‖∑ u ∈ S, c u * Complex.exp (Complex.I * u * t)‖ ≤ E2 := by
        intro t ht
        rw [hE2]
        refine taylor_mom hσ hσ1 (by positivity) ha (T := (h ^ K)⁻¹ * δ) (by positivity) (fun α hα => ?_) ht
        refine (mom α (by omega)).trans ?_
        gcongr α.factorial * (?_ * δ)
        exact inv_anti₀ (by positivity) (pow_le_pow_of_le_one hh.le hh1 (by omega))
      have h2 := HP S c _ E2 (by positivity) ha h1 t ht
      linarith
    · -- large carrier frequency: splitting
      obtain ⟨S', hS'⟩ : ∃ S' : Finset ℤ, S' = Finset.Icc (-(3 * M : ℤ)) (3 * M) := ⟨_, rfl⟩
      have hSS : S ⊆ S' := by rw [hS, hS']; intro u hu; have := Finset.mem_Icc.mp hu; rw [Finset.mem_Icc]; constructor <;> omega
      obtain ⟨a, ha⟩ : ∃ a : ℤ → ℂ, ∀ u, a u = if u ∈ S ∧ |u| ≤ |j - u| then c u else 0 := ⟨_, fun _ => rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : ℤ → ℂ, ∀ w, b w = if (j + w) ∈ S ∧ ¬ |j + w| ≤ |w| then c (j + w) else 0 := ⟨_, fun _ => rfl⟩
      have hab : ∀ f : ℤ → ℂ, ∑ u ∈ S, c u * f u = ∑ u ∈ S', a u * f u + ∑ w ∈ S', b w * f (j + w) := by
        intro f
        have e1 : ∑ u ∈ S', a u * f u = ∑ u ∈ S.filter (fun u => |u| ≤ |j - u|), c u * f u := by
          rw [Finset.sum_filter, ← Finset.sum_subset hSS (fun u _ hu => by rw [ha, ite_eq_right (fun h => hu h.1), zero_mul])]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [ha]; by_cases h : |u| ≤ |j - u|
          · rw [ite_eq_left ⟨hu, h⟩, ite_eq_left h]
          · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h, zero_mul]
        have e2 : ∑ w ∈ S', b w * f (j + w) = ∑ u ∈ S.filter (fun u => ¬ |u| ≤ |j - u|), c u * f u := by
          symm
          refine Finset.sum_bij_ne_zero (fun u _ _ => u - j) (fun u hu _ => ?_) (fun u _ _ u' _ _ h => by omega) (fun w hw hne => ?_) (fun u hu _ => ?_)
          · have h1 := (hSm u).mp (Finset.mem_filter.mp hu).1
            rw [abs_le] at h1; rw [hS', Finset.mem_Icc]; constructor <;> omega
          · have hbw : b w ≠ 0 := fun h => hne (by rw [h, zero_mul])
            rw [hb] at hbw
            have hcond : (j + w) ∈ S ∧ ¬ |j + w| ≤ |w| := by by_contra h; exact hbw (ite_eq_right h)
            refine ⟨j + w, Finset.mem_filter.mpr ⟨hcond.1, ?_⟩, ?_, by ring⟩
            · rw [show j - (j + w) = -w by ring, abs_neg]; exact hcond.2
            · intro h; apply hne; rw [hb, ite_eq_left hcond]; exact h
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
            have h3 : j + (u - j) = u := by ring
            have h4 : |u - j| = |j - u| := abs_sub_comm _ _
            rw [hb, h3, h4, ite_eq_left ⟨h1, h2⟩]
        rw [e1, e2, Finset.sum_filter_add_sum_filter_not]
      have ha' : ∀ u ∈ S', ‖a u‖ ≤ G * Real.exp (-(2 * σ * |(u : ℝ)|)) := by
        intro u _
        rw [ha]; split_ifs with h1
        · refine (hcb u h1.1).trans (le_of_eq ?_)
          have : |(u : ℝ)| ≤ |((j - u : ℤ) : ℝ)| := by exact_mod_cast h1.2
          rw [min_eq_left this]
        · rw [norm_zero]; positivity
      have hb' : ∀ w ∈ S', ‖b w‖ ≤ G * Real.exp (-(2 * σ * |(w : ℝ)|)) := by
        intro w _
        rw [hb]; split_ifs with h1
        · refine (hcb (j + w) h1.1).trans (le_of_eq ?_)
          have h2 : ((j - (j + w) : ℤ) : ℝ) = -(w : ℝ) := by push_cast; ring
          have h3 : |(w : ℝ)| ≤ |((j + w : ℤ) : ℝ)| := by exact_mod_cast (not_le.mp h1.2).le
          rw [h2, abs_neg, min_eq_right h3]
        · rw [norm_zero]; positivity
      have hjJ : (J0 : ℝ) ≤ |(j : ℝ)| := hjl.le
      have hNJ' : (N : ℝ) ≤ J0 := by exact_mod_cast hNJ
      have hj2 : |(j : ℝ)| ≤ 2 * M := by rw [abs_le]; constructor <;> [exact_mod_cast hj'.1; exact_mod_cast hj'.2]
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hmom : ∀ q ≤ 3 * N, ‖∑ u ∈ S', a u * (u : ℂ) ^ q + ∑ w ∈ S', b w * ((j : ℂ) + w) ^ q‖ ≤ (3 * N).factorial * ((h ^ (3 * N))⁻¹ * δ) := by
        intro q hq
        have h1 := hab fun u => (u : ℂ) ^ q
        have h2 : ∑ w ∈ S', b w * ((j : ℂ) + w) ^ q = ∑ w ∈ S', b w * (((j + w : ℤ) : ℂ)) ^ q := Finset.sum_congr rfl fun w _ => by push_cast; rfl
        rw [h2, ← h1]
        refine (mom q (by omega)).trans ?_
        have h3 : (q.factorial : ℝ) ≤ (3 * N).factorial := by exact_mod_cast Nat.factorial_le hq
        have h4 : (h ^ q)⁻¹ ≤ (h ^ (3 * N))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_of_le_one hh.le hh1 hq)
        gcongr
      have hsep : ∀ t : ℝ, |t| ≤ σ / 4 → ‖∑ u ∈ S', a u * Complex.exp (Complex.I * u * t)‖ ≤ E1 ∧ ‖∑ w ∈ S', b w * Complex.exp (Complex.I * w * t)‖ ≤ E1 := by
        intro t ht
        have h1 := sep_small hσ hσ1 hG ha' hb' hN (hNJ'.trans hjJ) hmom (by positivity) ht rfl
        have h2 : 2 * (9 ^ N * ((1 + |(j : ℝ)|) ^ (3 * N) * ((3 * N).factorial * ((h ^ (3 * N))⁻¹ * δ))) +
            4 * G * gammaSum σ * (7200 * Real.exp 1 * σ⁻¹ ^ 5) ^ N * (N / |(j : ℝ)|) ^ (N - N / 2)) + G * gammaSum σ * (1 / 2) ^ (N / 2 + 1) ≤ E1 := by
          rw [hE1]; gcongr
          all_goals first | positivity | (have : 0 < J0 := by omega
                                          exact_mod_cast this)
        exact ⟨h1.1.trans h2, h1.2.trans h2⟩
      have h1 := HP S' a G E1 hG ha' (fun t ht => (hsep t ht).1) t ht
      have h2 := HP S' b G E1 hG hb' (fun t ht => (hsep t ht).2) t ht
      have h3 := hab fun u => Complex.exp (Complex.I * u * t)
      have h4 : ∑ w ∈ S', b w * Complex.exp (Complex.I * ((j + w : ℤ) : ℂ) * t) = Complex.exp (Complex.I * j * t) * ∑ w ∈ S', b w * Complex.exp (Complex.I * w * t) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [h3, h4]
      have h5 : ‖Complex.exp (Complex.I * j * t)‖ = 1 := by
        rw [show Complex.I * (j : ℂ) * t = ((j * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, h5, one_mul]; linarith
  rw [Ph_psi]
  refine (norm_sum_le_of_le _ fun j hj => ?_).trans (le_of_eq (by
    rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
    have : ((2 * M : ℤ) + 1 - -(2 * M : ℤ)).toNat = 4 * M + 1 := by omega
    rw [this]; push_cast; rfl))
  have h5 : ‖Complex.exp (Complex.I * j * s)‖ = 1 := by
    rw [show Complex.I * (j : ℂ) * s = ((j * s : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, h5, one_mul]; exact one j hj

end PaperVerify.IM8

#print axioms PaperVerify.IM8.mom_small
#print axioms PaperVerify.IM8.circ_sep
