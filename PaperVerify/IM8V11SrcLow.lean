import PaperVerify.IM8V11SrcMain
import PaperVerify.IM8V11Preset

/-!
# The lower bound in cor:sources

* `noise_dom`: `noise_lin` holds for arbitrary readings controlled by `dLin κ`;
* `src_third`: when `2304𝔰²(log L)⁸ ≤ δL⁴`, the third term `[(√𝔰 + log L)(log L)²]^{-(s-t)}` (from `main_src`);
* **`sources_lower`**, `sources_lower_MC`: for all `𝔰 ≥ 1`, `L ≥ L₀` and any list with at most `𝔰` sources (or
  receivers) (with no restriction on the number of receivers, and without requiring the pairs to be off the diagonal),
  `c max{L^{-(s-t)}, [max{√𝔰, log L}(log L)²]^{-(s-t)}} ≤ R`, with noise measured in RMS (`‖e‖ ≤ √m e^{-L}`).
  Borsuk–Ulam is not used.
-/

open MeasureTheory Metric Set Filter Topology
open scoped Real ENNReal

namespace PaperVerify.IM8
namespace Setup
variable {S : Setup}

/-- Noise lower bound (readings controlled by `dLin κ`). -/
theorem noise_dom (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t)
    (hts : t < S.s) : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ), (∀ i, ‖κ i‖ ≤ 1) →
      ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (dat : S.KK → Y), (∀ q1 q2, ‖dat q1 - dat q2‖ ≤ ‖dLin κ q1 - dLin κ q2‖) →
      ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ENNReal.ofReal (c * Real.log (1 / ε) ^ (-(S.s - t))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) dat 0) (Real.sqrt m * ε) := by
  obtain ⟨qp, qm, e1, e2, b, C, hb, hC, e3⟩ := examples_KP h0 hn hM
  obtain ⟨ct, hct, e4⟩ := e2 t ht
  set p := S.s - t
  have hp : 0 < p := by simp only [p]; linarith
  set a := Real.log (C + 1)
  have ha : 0 ≤ a := Real.log_nonneg (by linarith)
  set kk := (a + 1) / b + 1
  have hkk : 0 < kk := by positivity
  refine ⟨ct * kk ^ (-p) / 2, by positivity, fun m κ hκ Y _ _ dat hdom ε hε hε1 => ?_⟩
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
  have hd : ‖dat (qp N) - dat (qm N)‖ ≤ 2 * (Real.sqrt m * ε) := by
    refine (hdom _ _).trans ?_
    have h1 := dLin_sub_le κ hκ (qp N) (qm N) hε.le fun x => (e3 N x).trans hdat
    have : 0 ≤ Real.sqrt m * ε := by positivity
    linarith
  exact risk_low (S := S) hts.le ht (e1 N).1 (e1 N).2 hd hsep


set_option maxHeartbeats 1000000 in
/-- **The third term under the source structure**: when `2304𝔰²(log L)⁸ ≤ δL⁴`, for any list with at most `𝔰`
sources (or receivers), `c[(√𝔰 + log L)(log L)²]^{-(s-t)} ≤ R`. -/
theorem src_third (S : Setup) (h0 : (0 : E3) ∈ interior S.K) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {t : ℝ} (ht0 : 0 ≤ t) (hts : t < S.s) :
    ∃ (c δ L₀ : ℝ), 0 < c ∧ 0 < δ ∧ ∀ L ≥ L₀, ∀ 𝔰 : ℕ, 1 ≤ 𝔰 → ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) * Real.log L ^ 8 ≤ δ * L ^ 4 →
      ∀ (m : ℕ) (z : Fin m → S.Γ × S.Γ),
      ((Finset.univ.image fun i => (z i).2).card ≤ 𝔰 ∨ (Finset.univ.image fun i => (z i).1).card ≤ 𝔰) →
      ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (dat : S.KK → Y), (∀ q1 q2, ‖dat q1 - dat q2‖ ≤ ‖dCZ z q1 - dCZ z q2‖) →
      ENNReal.ofReal (c * ((Real.sqrt 𝔰 + Real.log L) * Real.log L ^ 2) ^ (-(S.s - t))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) dat 0) (Real.sqrt m * Real.exp (-L)) := by
  classical
  obtain ⟨ct, C, hct, hC, H⟩ := main_src S h0 hσ hM ht0 hts
  obtain ⟨p, hp⟩ : ∃ p, p = S.s - t := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; linarith
  rw [← hp] at H ⊢
  obtain ⟨δ, CJ, n₀, hδ, hCJ, H⟩ := H 1 one_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 28 * CJ + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨ct / 2 * K ^ (-p), δ / 16, max (max 3 n₀) (2 * Real.log (32 * C + 1)), by positivity, by positivity,
    fun L hL 𝔰 h𝔰 hmL m z hz Y _ _ dat hdat => ?_⟩
  have l2 : 3 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l3 : (n₀ : ℝ) ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have l4 : 2 * Real.log (32 * C + 1) ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hlL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; have := Real.exp_one_lt_d9; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈2 * L⌉₊ := ⟨_, rfl⟩
  have hnl : 2 * L ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hnu : (n : ℝ) ≤ 3 * L := by rw [hn]; have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * L); linarith
  have hnn : n₀ ≤ n := by
    have : (n₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : Real.log n ≤ 2 * Real.log L := by
    calc Real.log n ≤ Real.log (L ^ 2) := Real.log_le_log hn0 (by nlinarith)
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hcond : ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 := by
    have b0 : (0 : ℝ) ≤ ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) * Real.log n ^ 8 ≤ ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) * (2 * Real.log L) ^ 8 := by gcongr
      _ = 256 * (((2304 * 𝔰 ^ 2 : ℕ) : ℝ) * Real.log L ^ 8) := by ring
      _ ≤ 256 * (δ / 16 * L ^ 4) := by gcongr
      _ = δ * (2 * L) ^ 4 := by ring
      _ ≤ δ * (n : ℝ) ^ 4 := by gcongr
  -- the set of sources (or receivers)
  obtain ⟨T, hT, hzT⟩ : ∃ T : Finset S.Γ, T.card ≤ 𝔰 ∧
      ((∀ i, (z i).2 ∈ T) ∨ (∀ i, (z i).1 ∈ T)) := by
    rcases hz with h | h
    · exact ⟨_, h, Or.inl fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    · exact ⟨_, h, Or.inr fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  obtain ⟨J, qp, qm, a1, a2, aJ, a3, a4, a5, a5', a6⟩ := H n hnn 𝔰 h𝔰 hcond T hT
  have hent : ∀ i, ‖S.WC qp (z i) - S.WC qm (z i)‖ ≤ C * (n : ℝ) ^ 2 * Real.exp (-n) := fun i => by
    rcases hzT with h | h
    · exact a5 (z i).1 (z i).2 (h i)
    · exact a5' (z i).2 (z i).1 (h i)
  have hexp : C * (n : ℝ) ^ 2 * Real.exp (-n) ≤ Real.exp (-L) := by
    have b1 : ((n : ℝ) / 4) ^ 2 / 2 ≤ Real.exp ((n : ℝ) / 4) := by
      have := Real.pow_div_factorial_le_exp (x := (n : ℝ) / 4) (by positivity) 2
      simpa using this
    have b2 : (n : ℝ) ^ 2 ≤ 32 * Real.exp ((n : ℝ) / 4) := by nlinarith
    have b3 : 32 * C + 1 ≤ Real.exp (L / 2) := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b4 : Real.exp ((n : ℝ) / 4) * Real.exp (-n) ≤ Real.exp (-(L / 2)) * Real.exp (-L) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have b5 : Real.exp (L / 2) * Real.exp (-(L / 2)) = 1 := by rw [← Real.exp_add]; simp
    have b6 := Real.exp_pos (-L)
    have b7 := Real.exp_pos (-(L / 2))
    calc C * (n : ℝ) ^ 2 * Real.exp (-n) ≤ C * (32 * Real.exp ((n : ℝ) / 4)) * Real.exp (-n) := by gcongr
      _ = 32 * C * (Real.exp ((n : ℝ) / 4) * Real.exp (-n)) := by ring
      _ ≤ 32 * C * (Real.exp (-(L / 2)) * Real.exp (-L)) := by gcongr
      _ ≤ (32 * C + 1) * Real.exp (-(L / 2)) * Real.exp (-L) := by nlinarith
      _ ≤ Real.exp (L / 2) * Real.exp (-(L / 2)) * Real.exp (-L) := by gcongr
      _ = Real.exp (-L) := by rw [b5, one_mul]
  have hd : ‖dat qp - dat qm‖ ≤ 2 * (Real.sqrt m * Real.exp (-L)) := by
    refine (hdat qp qm).trans ?_
    have b1 := vec_le (u := dCZ z qp - dCZ z qm) (F := Real.exp (-L)) (by positivity) fun i => by
      have e : (dCZ z qp - dCZ z qm) i = S.WC qp (z i) - S.WC qm (z i) := rfl
      rw [e]; exact (hent i).trans hexp
    have : 0 ≤ Real.sqrt m * Real.exp (-L) := by positivity
    linarith
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast a1
  set Yv := (Real.sqrt 𝔰 + Real.log L) * Real.log L ^ 2 with hYv
  have hs0 : 0 ≤ Real.sqrt 𝔰 := Real.sqrt_nonneg _
  have hY0 : 0 < Yv := by rw [hYv]; positivity
  have h7 : ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ 7 * Real.sqrt 𝔰 := by
    have b1 : ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) ≤ (7 * Real.sqrt 𝔰) ^ 4 := by
      have : (7 * Real.sqrt 𝔰) ^ 4 = 2401 * (Real.sqrt 𝔰 ^ 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; nlinarith [sq_nonneg (𝔰 : ℝ)]
    calc ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((7 * Real.sqrt 𝔰) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) b1 (by norm_num)
      _ = 7 * Real.sqrt 𝔰 := by
          rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have hJY : (J : ℝ) ≤ K * Yv := by
    have b2 : ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + Real.log n ≤ 7 * (Real.sqrt 𝔰 + Real.log L) := by linarith
    have b3 : Real.log n ^ 2 ≤ 4 * Real.log L ^ 2 := by nlinarith
    have b5 : (((2304 * 𝔰 ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + Real.log n) * Real.log n ^ 2 ≤ 28 * Yv := by
      rw [hYv]
      calc _ ≤ (7 * (Real.sqrt 𝔰 + Real.log L)) * (4 * Real.log L ^ 2) := mul_le_mul b2 b3 (by positivity) (by positivity)
        _ = _ := by ring
    have b6 := mul_le_mul_of_nonneg_left b5 hCJ
    calc (J : ℝ) ≤ CJ * ((((2304 * 𝔰 ^ 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) + Real.log n) * Real.log n ^ 2) := aJ
      _ ≤ CJ * (28 * Yv) := b6
      _ ≤ K * Yv := by rw [hK]; nlinarith
  have hsep : 2 * (ct / 2 * K ^ (-p) * Yv ^ (-p)) ≤ hsN t (fun x => qp.1 x - qm.1 x) := by
    refine le_trans ?_ a6
    have b1 : (K * Yv) ^ (-p) ≤ (J : ℝ) ^ (-p) := Real.rpow_le_rpow_of_nonpos hJ0 hJY (by linarith)
    rw [Real.mul_rpow hK0.le hY0.le] at b1
    calc 2 * (ct / 2 * K ^ (-p) * Yv ^ (-p)) = ct * (K ^ (-p) * Yv ^ (-p)) := by ring
      _ ≤ _ := by gcongr
  exact risk_low (S := S) hts.le ht0 a3 a4 hd hsep

set_option maxHeartbeats 1000000 in
/-- **The lower bound in cor:sources**: for `L ≥ L₀`, all `𝔰 ≥ 1` and any finite list (any number of receivers),
if there are at most `𝔰` distinct sources, or at most `𝔰` distinct receivers, then
`c max{L^{-(s-t)}, [max{√𝔰, log L}(log L)²]^{-(s-t)}} ≤ R` (for any readings controlled by the complex data, which
includes both data maps). -/
theorem sources_lower (S : Setup) (h0 : (0 : E3) ∈ interior S.K) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {t : ℝ} (ht0 : 0 ≤ t)
    (hts : t < S.s) :
    ∃ (c L₀ : ℝ), 0 < c ∧ ∀ L ≥ L₀, ∀ 𝔰 : ℕ, 1 ≤ 𝔰 → ∀ (m : ℕ) (z : Fin m → S.Γ × S.Γ),
      ((Finset.univ.image fun i => (z i).2).card ≤ 𝔰 ∨ (Finset.univ.image fun i => (z i).1).card ≤ 𝔰) →
      ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (dat : S.KK → Y), (∀ q1 q2, ‖dat q1 - dat q2‖ ≤ ‖dCZ z q1 - dCZ z q2‖) →
      ENNReal.ofReal (c * max (L ^ (-(S.s - t))) ((max (Real.sqrt 𝔰) (Real.log L) * Real.log L ^ 2) ^ (-(S.s - t)))) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) dat 0) (Real.sqrt m * Real.exp (-L)) := by
  obtain ⟨c0, hc0, HN⟩ := noise_dom h0 hσ hM ht0 hts
  obtain ⟨c3, δ, L₃, hc3, hδ, H3⟩ := src_third S h0 hσ hM ht0 hts
  obtain ⟨p, hp⟩ : ∃ p, p = S.s - t := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; linarith
  rw [← hp] at HN H3 ⊢
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = δ / 2304 := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := by rw [hδ']; positivity
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = min (min c0 (c0 * δ' ^ (p / 4))) (c3 * 2 ^ (-p)) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcd]; exact lt_min (lt_min hc0 (by positivity)) (by positivity)
  have hcc0 : c ≤ c0 := by rw [hcd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hcδ : c ≤ c0 * δ' ^ (p / 4) := by rw [hcd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hc3' : c ≤ c3 * 2 ^ (-p) := by rw [hcd]; exact min_le_right _ _
  refine ⟨c, max L₃ 3, hc, fun L hL 𝔰 h𝔰 m z hz Y _ _ dat hdat => ?_⟩
  have hL3 : L₃ ≤ L := (le_max_left _ _).trans hL
  have hL0 : 3 ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hlL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; have := Real.exp_one_lt_d9; linarith
  have hε : Real.exp (-L) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have hlogε : Real.log (1 / Real.exp (-L)) = L := by rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  set R := minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) dat 0) (Real.sqrt m * Real.exp (-L))
  have hN : ENNReal.ofReal (c0 * L ^ (-p)) ≤ R := by
    have h := HN m (fun i => evR (z i)) (fun i => evR_norm _) dat (fun q1 q2 => hdat q1 q2) (Real.exp (-L)) (Real.exp_pos _) hε
    rwa [hlogε] at h
  have hs0 : 0 ≤ Real.sqrt 𝔰 := Real.sqrt_nonneg _
  set Z := max (Real.sqrt 𝔰) (Real.log L) * Real.log L ^ 2 with hZ
  have hZ0 : 0 < Z := by rw [hZ]; have := le_max_right (Real.sqrt 𝔰) (Real.log L); positivity
  have hmax : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ENNReal.ofReal b ≤ R → ENNReal.ofReal a ≤ R := fun a b _ hab h => (ENNReal.ofReal_le_ofReal hab).trans h
  have hT : ENNReal.ofReal (c * Z ^ (-p)) ≤ R := by
    by_cases hbig : ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) * Real.log L ^ 8 ≤ δ * L ^ 4
    · have h3 := H3 L hL3 𝔰 h𝔰 hbig m z hz dat hdat
      have h1 : (Real.sqrt 𝔰 + Real.log L) * Real.log L ^ 2 ≤ 2 * Z := by
        have b1 : Real.sqrt 𝔰 + Real.log L ≤ 2 * max (Real.sqrt 𝔰) (Real.log L) := by
          have := le_max_left (Real.sqrt 𝔰) (Real.log L); have := le_max_right (Real.sqrt 𝔰) (Real.log L); linarith
        rw [hZ]; nlinarith [sq_nonneg (Real.log L)]
      have h2 : (2 * Z) ^ (-p) ≤ ((Real.sqrt 𝔰 + Real.log L) * Real.log L ^ 2) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      rw [Real.mul_rpow (by norm_num) hZ0.le] at h2
      refine hmax _ _ (by positivity) ?_ h3
      calc c * Z ^ (-p) ≤ c3 * 2 ^ (-p) * Z ^ (-p) := by gcongr
        _ = c3 * (2 ^ (-p) * Z ^ (-p)) := by ring
        _ ≤ _ := by gcongr
    · push_neg at hbig
      -- `Z ≥ √𝔰 (log L)² > δ'^{1/4} L`
      have hA : δ' ^ (1 / 4 : ℝ) * L ≤ Real.sqrt 𝔰 * Real.log L ^ 2 := by
        by_contra hh
        push_neg at hh
        have b1 : (Real.sqrt 𝔰 * Real.log L ^ 2) ^ 4 ≤ (δ' ^ (1 / 4 : ℝ) * L) ^ 4 := by
          have : 0 ≤ Real.sqrt 𝔰 * Real.log L ^ 2 := by positivity
          exact pow_le_pow_left₀ this hh.le 4
        have b2 : (Real.sqrt 𝔰 * Real.log L ^ 2) ^ 4 = (𝔰 : ℝ) ^ 2 * Real.log L ^ 8 := by
          have : (Real.sqrt 𝔰 * Real.log L ^ 2) ^ 4 = (Real.sqrt 𝔰 ^ 2) ^ 2 * Real.log L ^ 8 := by ring
          rw [this, Real.sq_sqrt (Nat.cast_nonneg _)]
        have b3 : (δ' ^ (1 / 4 : ℝ) * L) ^ 4 = δ' * L ^ 4 := by
          rw [mul_pow, ← Real.rpow_natCast (δ' ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hδ'0.le]; norm_num
        rw [b2, b3] at b1
        have b4 : ((2304 * 𝔰 ^ 2 : ℕ) : ℝ) * Real.log L ^ 8 = 2304 * ((𝔰 : ℝ) ^ 2 * Real.log L ^ 8) := by push_cast; ring
        rw [b4] at hbig
        have b5 : δ = 2304 * δ' := by rw [hδ']; ring
        rw [b5] at hbig
        nlinarith
      have hAZ : Real.sqrt 𝔰 * Real.log L ^ 2 ≤ Z := by
        rw [hZ]; gcongr; exact le_max_left _ _
      have h1 : δ' ^ (1 / 4 : ℝ) * L ≤ Z := hA.trans hAZ
      have h2 : Z ^ (-p) ≤ (δ' ^ (1 / 4 : ℝ) * L) ^ (-p) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      rw [Real.mul_rpow (by positivity) hLpos.le, ← Real.rpow_mul hδ'0.le] at h2
      refine hmax _ _ (by positivity) ?_ hN
      calc c * Z ^ (-p) ≤ c * (δ' ^ (1 / 4 * -p) * L ^ (-p)) := by gcongr
        _ ≤ c0 * δ' ^ (p / 4) * (δ' ^ (1 / 4 * -p) * L ^ (-p)) := by gcongr
        _ = c0 * L ^ (-p) * (δ' ^ (p / 4) * δ' ^ (1 / 4 * -p)) := by ring
        _ = c0 * L ^ (-p) := by rw [← Real.rpow_add hδ'0, show p / 4 + 1 / 4 * -p = 0 by ring, Real.rpow_zero, mul_one]
  have e : c * max (L ^ (-p)) (Z ^ (-p)) = max (c * L ^ (-p)) (c * Z ^ (-p)) := mul_max_of_nonneg _ _ hc.le
  rw [e, ENNReal.ofReal_max]
  refine max_le ?_ hT
  exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans hN

/-- The two data maps (modulus and complex data). -/
theorem sources_lower_MC (S : Setup) (h0 : (0 : E3) ∈ interior S.K) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {t : ℝ} (ht0 : 0 ≤ t)
    (hts : t < S.s) :
    ∃ (c L₀ : ℝ), 0 < c ∧ ∀ L ≥ L₀, ∀ 𝔰 : ℕ, 1 ≤ 𝔰 → ∀ (m : ℕ) (z : Fin m → S.Γ × S.Γ),
      ((Finset.univ.image fun i => (z i).2).card ≤ 𝔰 ∨ (Finset.univ.image fun i => (z i).1).card ≤ 𝔰) →
      ENNReal.ofReal (c * max (L ^ (-(S.s - t))) ((max (Real.sqrt 𝔰) (Real.log L) * Real.log L ^ 2) ^ (-(S.s - t)))) ≤
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * Real.exp (-L)) ∧
      ENNReal.ofReal (c * max (L ^ (-(S.s - t))) ((max (Real.sqrt 𝔰) (Real.log L) * Real.log L ^ 2) ^ (-(S.s - t)))) ≤
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * Real.exp (-L)) := by
  obtain ⟨c, L₀, hc, H⟩ := sources_lower S h0 hσ hM ht0 hts
  exact ⟨c, L₀, hc, fun L hL 𝔰 h𝔰 m z hz =>
    ⟨H L hL 𝔰 h𝔰 m z hz (dMZ z) (fun q1 q2 => dM_le_dC z q1 q2), H L hL 𝔰 h𝔰 m z hz (dCZ z) (fun _ _ => le_rfl)⟩⟩

end Setup
end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.noise_dom
#print axioms PaperVerify.IM8.Setup.src_third
#print axioms PaperVerify.IM8.Setup.sources_lower
#print axioms PaperVerify.IM8.Setup.sources_lower_MC
