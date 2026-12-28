import PaperVerify.IM8V11Rate

/-!
# cor:preset (preset linear measurements, three-term lower bound)

* `WC_cont`: `q ↦ W_q ∈ C(Γ²;ℂ)` is continuous (sup norm);
* `noise_lin`, `space_lin`: `smp_noise` and `smp_space` hold for arbitrary real-linear readings
  `κ_i : C(Γ²;ℂ) → ℂ` of norm `≤ 1`;
* `three_terms`: combination of the three lower bounds;
* **`cor_preset_v11`**: for all `m ≥ 1`, `L ≥ L₀` and any `m` readings,
  `c max{L^{-(s-t)}, m^{-(s-t)/3}, [m^{1/4}(log L)²]^{-(s-t)}} ≤ R`; evaluation at point pairs gives the upper bound
  `C max{m^{-(s-t)/4}, L^{-(s-t)}}`.
  Conditional on Borsuk–Ulam (used only for the term `m^{-(s-t)/3}`).
-/

open MeasureTheory Metric Set Filter Topology
open scoped Real ENNReal

namespace PaperVerify.IM8
namespace Setup
variable {S : Setup}

theorem WC_cont : Continuous (fun q : S.KK => S.WC q) := by
  rw [continuous_iff_continuousAt]
  intro q0
  rw [Metric.continuousAt_iff']
  intro ε hε
  filter_upwards [S.WΓ_unif q0 (half_pos hε)] with q hq
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by linarith)).mpr fun x => ?_) (half_lt_self hε)
  rw [ContinuousMap.sub_apply, WC_ap, WC_ap]; exact hq x

theorem dLin_sub_le {m : ℕ} (κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ) (hκ : ∀ i, ‖κ i‖ ≤ 1) (q1 q2 : S.KK) {F : ℝ} (hF : 0 ≤ F)
    (h : ∀ x, ‖S.WΓ q1 x - S.WΓ q2 x‖ ≤ F) : ‖dLin κ q1 - dLin κ q2‖ ≤ Real.sqrt m * F := by
  have hW : ‖S.WC q1 - S.WC q2‖ ≤ F := (ContinuousMap.norm_le _ hF).mpr fun x => by
    rw [ContinuousMap.sub_apply, WC_ap, WC_ap]; exact h x
  refine vec_le hF fun i => ?_
  have e : (dLin κ q1 - dLin κ q2) i = κ i (S.WC q1) - κ i (S.WC q2) := rfl
  rw [e, ← map_sub]
  exact ((κ i).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hκ i)).trans hW)

/-- Noise lower bound (general readings). -/
theorem noise_lin (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t)
    (hts : t < S.s) : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ), (∀ i, ‖κ i‖ ≤ 1) →
      ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ENNReal.ofReal (c * Real.log (1 / ε) ^ (-(S.s - t))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dLin κ) 0) (Real.sqrt m * ε) := by
  obtain ⟨qp, qm, e1, e2, b, C, hb, hC, e3⟩ := examples_KP h0 hn hM
  obtain ⟨ct, hct, e4⟩ := e2 t ht
  set p := S.s - t
  have hp : 0 < p := by simp only [p]; linarith
  set a := Real.log (C + 1)
  have ha : 0 ≤ a := Real.log_nonneg (by linarith)
  set kk := (a + 1) / b + 1
  have hkk : 0 < kk := by positivity
  refine ⟨ct * kk ^ (-p) / 2, by positivity, fun m κ hκ ε hε hε1 => ?_⟩
  set L := Real.log (1 / ε)
  have hL : 1 ≤ L := by
    simp only [L]; rw [one_div, Real.log_inv, le_neg]
    calc Real.log ε ≤ Real.log (Real.exp (-1)) := Real.log_le_log hε hε1
      _ = -1 := Real.log_exp _
  have hεL : ε = Real.exp (-L) := by simp only [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  set N := ⌈(a + L) / b⌉₊
  have hNx : (a + L) / b ≤ N := Nat.le_ceil _
  have hpos : 0 < (a + L) / b := by positivity
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hpos))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNκ : (N : ℝ) ≤ kk * L := by
    have h1 := (Nat.ceil_lt_add_one hpos.le).le
    have h2 : (a + L) / b ≤ (a + 1) / b * L := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hb]; nlinarith
    calc (N : ℝ) ≤ (a + L) / b + 1 := h1
      _ ≤ (a + 1) / b * L + 1 * L := by linarith
      _ = kk * L := by simp only [kk]; ring
  have hdat : C * Real.exp (-(b * N)) ≤ ε := by
    have h1 : a + L ≤ b * N := by rw [div_le_iff₀ hb] at hNx; linarith
    have h2 : Real.exp (-(b * N)) ≤ Real.exp (-a) * Real.exp (-L) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-a) = (C + 1)⁻¹ := by simp only [a]; rw [Real.exp_neg, Real.exp_log (by linarith)]
    rw [h3, ← hεL] at h2
    calc C * Real.exp (-(b * N)) ≤ C * ((C + 1)⁻¹ * ε) := mul_le_mul_of_nonneg_left h2 hC
      _ = C / (C + 1) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) hε.le
      _ = ε := one_mul _
  have hsep : 2 * (ct * kk ^ (-p) / 2 * L ^ (-p)) ≤ hsN t (fun x => (qp N).1 x - (qm N).1 x) := by
    refine le_trans ?_ (e4 N hN1)
    rw [show 2 * (ct * kk ^ (-p) / 2 * L ^ (-p)) = ct * (kk ^ (-p) * L ^ (-p)) by ring, ← Real.mul_rpow hkk.le (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hNr hNκ (by linarith)) hct.le
  have hd : ‖dLin κ (qp N) - dLin κ (qm N)‖ ≤ 2 * (Real.sqrt m * ε) := by
    have h1 := dLin_sub_le κ hκ (qp N) (qm N) hε.le fun x => (e3 N x).trans hdat
    have : 0 ≤ Real.sqrt m * ε := by positivity
    linarith
  exact risk_low (S := S) hts.le ht (e1 N).1 (e1 N).2 hd hsep

/-- Spatial lower bound (general readings; Borsuk–Ulam as a hypothesis). -/
theorem space_lin (hBU : BorsukUlam) (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (_ : 1 ≤ m) (κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ) (e : ℝ), 0 ≤ e →
      ENNReal.ofReal (c * (m : ℝ) ^ (-(S.s - t) / 3)) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dLin κ) 0) e := by
  obtain ⟨c, hc, hfam⟩ := odd_family h0 hn hM ht hts
  set p := S.s - t
  have hp : 0 < p := by simp only [p]; linarith
  refine ⟨c * 3 ^ (-p / 3), by positivity, fun m hm κ e he => ?_⟩
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨Q, hQc, hQK, hsep⟩ := hfam (m * 2 + 1) (by omega)
  have hx : ∀ a, 2 * (c * 3 ^ (-p / 3) * (m : ℝ) ^ (-p / 3)) ≤ hsN t (fun x => (Q a).1 x - (Q (-a)).1 x) := by
    intro a
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le_two) (hsep a)
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by linarith)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) hc.le
    push_cast; linarith
  obtain ⟨a, ha⟩ := bu_pairs hBU hQc (g := fun q i => κ i (S.WC q)) fun i => (κ i).continuous.comp WC_cont
  have hA : dLin κ (Q a) = dLin κ (Q (-a)) := by
    have h1 : (fun i => κ i (S.WC (Q a))) = fun i => κ i (S.WC (Q (-a))) := funext ha
    show WithLp.toLp 2 (fun i => κ i (S.WC (Q a))) = WithLp.toLp 2 (fun i => κ i (S.WC (Q (-a))))
    rw [h1]
  exact risk_of_pair (A := dLin κ) hts.le ht (hQK a) (hQK (-a)) hA he (hx a)

/-- Combination of the three lower bounds (the argument in `th_rate_v11`, stated separately). -/
theorem three_terms {c0 c3 δ p L : ℝ} {m : ℕ} {R : ENNReal} (hp0 : 0 < p) (hc0 : 0 < c0) (hc3 : 0 < c3) (hδ : 0 < δ)
    (hL0 : 3 ≤ L) (hm : 1 ≤ m)
    (hR1 : ENNReal.ofReal (c0 * max ((m : ℝ) ^ (-p / 3)) (L ^ (-p))) ≤ R)
    (hR3 : (m : ℝ) * Real.log L ^ 8 ≤ δ * L ^ 4 →
      ENNReal.ofReal (c3 * (((m : ℝ) ^ (1 / 4 : ℝ) + Real.log L) * Real.log L ^ 2) ^ (-p)) ≤ R) :
    ENNReal.ofReal (min (min c0 (c0 * δ ^ (p / 4))) (c3 * 2 ^ (-p)) *
      max (max (L ^ (-p)) ((m : ℝ) ^ (-p / 3))) (((m : ℝ) ^ (1 / 4 : ℝ) * Real.log L ^ 2) ^ (-p))) ≤ R := by
  set c := min (min c0 (c0 * δ ^ (p / 4))) (c3 * 2 ^ (-p)) with hcd
  have hc : 0 < c := lt_min (lt_min hc0 (by positivity)) (by positivity)
  have hcc0 : c ≤ c0 := (min_le_left _ _).trans (min_le_left _ _)
  have hcδ : c ≤ c0 * δ ^ (p / 4) := (min_le_left _ _).trans (min_le_right _ _)
  have hc3' : c ≤ c3 * 2 ^ (-p) := min_le_right _ _
  have hLpos : 0 < L := by linarith
  have hlL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; have := Real.exp_one_lt_d9; linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := by linarith
  set Y0 := (m : ℝ) ^ (1 / 4 : ℝ) * Real.log L ^ 2 with hY0
  have hmq1 : 1 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
  have hY0pos : 0 < Y0 := by rw [hY0]; positivity
  have hmax : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ENNReal.ofReal b ≤ R → ENNReal.ofReal a ≤ R := fun a b _ hab h => (ENNReal.ofReal_le_ofReal hab).trans h
  have hL1 : ENNReal.ofReal (c0 * L ^ (-p)) ≤ R := hmax _ _ (by positivity) (by gcongr; exact le_max_right _ _) hR1
  have hM3 : ENNReal.ofReal (c0 * (m : ℝ) ^ (-p / 3)) ≤ R := hmax _ _ (by positivity) (by gcongr; exact le_max_left _ _) hR1
  have hT : ENNReal.ofReal (c * Y0 ^ (-p)) ≤ R := by
    by_cases hbig : (m : ℝ) * Real.log L ^ 8 ≤ δ * L ^ 4
    · by_cases hsmall : Real.log L ≤ (m : ℝ) ^ (1 / 4 : ℝ)
      · -- `(m^{1/4} + log L)(log L)² ≤ 2Y₀`
        have h1 : ((m : ℝ) ^ (1 / 4 : ℝ) + Real.log L) * Real.log L ^ 2 ≤ 2 * Y0 := by
          rw [hY0]; nlinarith [sq_nonneg (Real.log L)]
        have h2 : (2 * Y0) ^ (-p) ≤ (((m : ℝ) ^ (1 / 4 : ℝ) + Real.log L) * Real.log L ^ 2) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
        rw [Real.mul_rpow (by norm_num) hY0pos.le] at h2
        refine hmax _ _ (by positivity) ?_ (hR3 hbig)
        calc c * Y0 ^ (-p) ≤ c3 * 2 ^ (-p) * Y0 ^ (-p) := by gcongr
          _ = c3 * (2 ^ (-p) * Y0 ^ (-p)) := by ring
          _ ≤ _ := by gcongr
      · -- `m^{1/4} < log L`: `Y₀ ≥ m^{1/3}`
        push_neg at hsmall
        have h1 : (m : ℝ) ^ (1 / 3 : ℝ) ≤ Y0 := by
          have e1 : (m : ℝ) ^ (1 / 3 : ℝ) = (m : ℝ) ^ (1 / 4 : ℝ) * ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul hm0, ← Real.rpow_add (by linarith)]; norm_num
          have e2 : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) ≤ Real.log L ^ 2 := by
            calc ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_self_of_one_le hmq1 (by norm_num)
              _ ≤ Real.log L := hsmall.le
              _ ≤ Real.log L ^ 2 := le_self_pow₀ hlL (by norm_num)
          rw [e1, hY0]; gcongr
        have h2 : Y0 ^ (-p) ≤ ((m : ℝ) ^ (1 / 3 : ℝ)) ^ (-p) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
        rw [← Real.rpow_mul hm0, show (1 / 3 : ℝ) * -p = -p / 3 by ring] at h2
        exact hmax _ _ (by positivity) (mul_le_mul hcc0 h2 (by positivity) hc0.le) hM3
    · -- `m(log L)^8 > δL^4`: `Y₀ > δ^{1/4} L`
      push_neg at hbig
      have h1 : δ ^ (1 / 4 : ℝ) * L ≤ Y0 := by
        have a1 : (δ * L ^ 4) ^ (1 / 4 : ℝ) ≤ ((m : ℝ) * Real.log L ^ 8) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbig.le (by norm_num)
        have a2 : (δ * L ^ 4) ^ (1 / 4 : ℝ) = δ ^ (1 / 4 : ℝ) * L := by
          rw [Real.mul_rpow hδ.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
        have a3 : ((m : ℝ) * Real.log L ^ 8) ^ (1 / 4 : ℝ) = Y0 := by
          rw [Real.mul_rpow hm0 (by positivity), ← Real.rpow_natCast (Real.log L) 8, ← Real.rpow_mul (by linarith), hY0]
          norm_num
        rw [a2, a3] at a1; exact a1
      have h2 : Y0 ^ (-p) ≤ (δ ^ (1 / 4 : ℝ) * L) ^ (-p) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      rw [Real.mul_rpow (by positivity) hLpos.le, ← Real.rpow_mul hδ.le] at h2
      refine hmax _ _ (by positivity) ?_ hL1
      calc c * Y0 ^ (-p) ≤ c * (δ ^ (1 / 4 * -p) * L ^ (-p)) := by gcongr
        _ ≤ c0 * δ ^ (p / 4) * (δ ^ (1 / 4 * -p) * L ^ (-p)) := by gcongr
        _ = c0 * L ^ (-p) * (δ ^ (p / 4) * δ ^ (1 / 4 * -p)) := by ring
        _ = c0 * L ^ (-p) := by rw [← Real.rpow_add hδ, show p / 4 + 1 / 4 * -p = 0 by ring, Real.rpow_zero, mul_one]
  -- combination
  have e : c * max (max (L ^ (-p)) ((m : ℝ) ^ (-p / 3))) (Y0 ^ (-p)) = max (max (c * L ^ (-p)) (c * (m : ℝ) ^ (-p / 3))) (c * Y0 ^ (-p)) := by
    rw [mul_max_of_nonneg _ _ hc.le, mul_max_of_nonneg _ _ hc.le]
  rw [e, ENNReal.ofReal_max, ENNReal.ofReal_max]
  refine max_le (max_le ?_ ?_) hT
  · exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans hL1
  · exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans hM3

/-- **cor:preset (v11) **. -/
theorem cor_preset_v11 (hBU : BorsukUlam) (X : S.ExtR) {σΓ : Measure S.Γ} (hσΓ : SurfDens σΓ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σΓ.prod σΓ) U) (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ c C L₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ L₀ ∧ ∀ m : ℕ, 1 ≤ m →
      (∀ (κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ), (∀ i, ‖κ i‖ ≤ 1) → ∀ L : ℝ, L₀ ≤ L →
        ENNReal.ofReal (c * max (max (L ^ (-(S.s - t))) ((m : ℝ) ^ (-(S.s - t) / 3))) (((m : ℝ) ^ (1 / 4 : ℝ) * Real.log L ^ 2) ^ (-(S.s - t)))) ≤
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dLin κ) 0) (Real.sqrt m * Real.exp (-L))) ∧
      ∃ κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ, (∀ i, ‖κ i‖ ≤ 1) ∧ ∀ L : ℝ, 1 ≤ L →
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dLin κ) 0) (Real.sqrt m * Real.exp (-L)) ≤
          ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 4)) (L ^ (-(S.s - t)))) := by
  obtain ⟨c1, hc1, H1⟩ := noise_lin h0 hn hM ht hts
  obtain ⟨c2, hc2, H2⟩ := space_lin hBU h0 hn hM ht hts
  obtain ⟨c3, δ, L₃, hc3, hδ, H3⟩ := rate_third S h0 hn hM ht hts
  obtain ⟨_, C, L₀', _, hC, _, HU⟩ := th_rate_v11 hBU X hσΓ hU hUX hUpos h0 hn hM ht hts
  obtain ⟨p, hp⟩ : ∃ p, p = S.s - t := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; linarith
  rw [← hp] at H1 H2 H3 HU ⊢
  set c0 := min c1 c2
  have hc0 : 0 < c0 := lt_min hc1 hc2
  refine ⟨min (min c0 (c0 * δ ^ (p / 4))) (c3 * 2 ^ (-p)), C, max L₃ 3, lt_min (lt_min hc0 (by positivity)) (by positivity), hC,
    by linarith [le_max_right L₃ 3], fun m hm => ⟨fun κ hκ L hL => ?_, ?_⟩⟩
  · have hL3 : L₃ ≤ L := (le_max_left _ _).trans hL
    have hL0 : 3 ≤ L := (le_max_right _ _).trans hL
    have hε : Real.exp (-L) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have hlogε : Real.log (1 / Real.exp (-L)) = L := by rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    have a1 := H1 m κ hκ (Real.exp (-L)) (Real.exp_pos _) hε
    rw [hlogε] at a1
    have a2 := H2 m hm κ (Real.sqrt m * Real.exp (-L)) (by positivity)
    have hR1 : ENNReal.ofReal (c0 * max ((m : ℝ) ^ (-p / 3)) (L ^ (-p))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dLin κ) 0) (Real.sqrt m * Real.exp (-L)) := by
      rw [mul_max_of_nonneg _ _ hc0.le, ENNReal.ofReal_max]
      refine max_le ((ENNReal.ofReal_le_ofReal ?_).trans a2) ((ENNReal.ofReal_le_ofReal ?_).trans a1)
      · gcongr; exact min_le_right _ _
      · gcongr; exact min_le_left _ _
    exact three_terms hp0 hc0 hc3 hδ hL0 hm hR1 fun hb => H3 L hL3 m κ hκ hb (dLin κ) (fun _ _ => le_rfl)
  · obtain ⟨z, -, -, hz⟩ := HU m hm |>.2
    have e : dLin (fun i => evR (z i)) = dCZ z := funext fun q => rfl
    refine ⟨fun i => evR (z i), fun i => evR_norm _, fun L hL => ?_⟩
    rw [e]; exact (hz L hL).2

end Setup
end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.noise_lin
#print axioms PaperVerify.IM8.Setup.space_lin
#print axioms PaperVerify.IM8.Setup.three_terms
#print axioms PaperVerify.IM8.Setup.cor_preset_v11
