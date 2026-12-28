import PaperVerify.IM8V11SrcCount
import PaperVerify.IM8SrcUpper

/-!
# cor:sources: the exponent for `𝔰 = ⌈L^ρ⌉`

In the paper: if `U` contains an open patch and `𝔰 = ⌈L^ρ⌉` with fixed `ρ > 0`, then
`−log R_t^{src}(𝔰,ε)/log L` tends to `a min{1, ρ/2}`.

* `RsrcM`, `RsrcC`: the `R_t^{src}(𝔰, e^{-L})` of the paper (the infimum over all finite lists in `U` with at most
  `𝔰` distinct sources), for the two data maps;
* `lim_of_bounds`: two-sided bounds imply the limit (pure analysis);
* **`sources_limit`**.
-/

open MeasureTheory Metric Set Filter Topology
open scoped Real ENNReal

namespace PaperVerify.IM8

/-- Two-sided bounds ⇒ limit of the exponent. -/
theorem lim_of_bounds {a ρ c C L₀ : ℝ} (ha : 0 < a) (hρ : 0 < ρ) (hc : 0 < c) (hC : 0 < C) (R : ℝ → ENNReal)
    (hlo : ∀ L ≥ L₀, ENNReal.ofReal (c * max (L ^ (-a)) ((max (Real.sqrt (⌈L ^ ρ⌉₊ : ℕ)) (Real.log L) * Real.log L ^ 2) ^ (-a))) ≤ R L)
    (hhi : ∀ L ≥ L₀, R L ≤ ENNReal.ofReal (C * max (L ^ (-a)) (((⌈L ^ ρ⌉₊ : ℕ) : ℝ) ^ (-a / 2)))) :
    Tendsto (fun L => -Real.log (R L).toReal / Real.log L) atTop (𝓝 (a * min 1 (ρ / 2))) := by
  set μ := min 1 (ρ / 2) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (by positivity)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμρ : μ ≤ ρ / 2 := min_le_right _ _
  set K := Real.sqrt 2 + 2 / ρ with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨c', hc'⟩ : ∃ c', c' = c * min 1 (K ^ (-a)) := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; exact mul_pos hc (lt_min one_pos (by positivity))
  -- pointwise two-sided bounds
  have key : ∀ L ≥ max L₀ 3, a * μ - Real.log C / Real.log L ≤ -Real.log (R L).toReal / Real.log L ∧
      -Real.log (R L).toReal / Real.log L ≤ a * μ + (2 * a * Real.log (Real.log L) - Real.log c') / Real.log L := by
    intro L hL
    have hL0' : L₀ ≤ L := (le_max_left _ _).trans hL
    have hL3 : 3 ≤ L := (le_max_right _ _).trans hL
    have hLp : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hlL : 1 ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hLp]; have := Real.exp_one_lt_d9; linarith
    have hlpos : 0 < Real.log L := by linarith
    set 𝔰 : ℕ := ⌈L ^ ρ⌉₊ with h𝔰
    have hLρ1 : 1 ≤ L ^ ρ := Real.one_le_rpow hL1 hρ.le
    have h𝔰lo : L ^ ρ ≤ 𝔰 := Nat.le_ceil _
    have h𝔰hi : (𝔰 : ℝ) ≤ 2 * L ^ ρ := by have := Nat.ceil_lt_add_one (by positivity : 0 ≤ L ^ ρ); linarith
    have h𝔰0 : (0 : ℝ) < 𝔰 := by linarith
    -- upper bound: `hi ≤ C L^{-aμ}`
    have hhi' : C * max (L ^ (-a)) ((𝔰 : ℝ) ^ (-a / 2)) ≤ C * L ^ (-(a * μ)) := by
      gcongr
      refine max_le ?_ ?_
      · exact Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
      · calc (𝔰 : ℝ) ^ (-a / 2) ≤ (L ^ ρ) ^ (-a / 2) := Real.rpow_le_rpow_of_nonpos (by positivity) h𝔰lo (by linarith)
          _ = L ^ (ρ * (-a / 2)) := by rw [← Real.rpow_mul hLp.le]
          _ ≤ L ^ (-(a * μ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by nlinarith)
    -- lower bound: `lo ≥ c' L^{-aμ} (log L)^{-2a}`
    have hM : max (Real.sqrt 𝔰) (Real.log L) ≤ K * L ^ (ρ / 2) := by
      have hLh : 0 < L ^ (ρ / 2) := by positivity
      have e1 : Real.sqrt (L ^ ρ) = L ^ (ρ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLp.le]; ring_nf
      refine max_le ?_ ?_
      · calc Real.sqrt 𝔰 ≤ Real.sqrt (2 * L ^ ρ) := Real.sqrt_le_sqrt h𝔰hi
          _ = Real.sqrt 2 * L ^ (ρ / 2) := by rw [Real.sqrt_mul (by norm_num), e1]
          _ ≤ K * L ^ (ρ / 2) := by gcongr; rw [hK]; linarith [(by positivity : (0 : ℝ) < 2 / ρ)]
      · have h1 : Real.log (L ^ (ρ / 2)) ≤ L ^ (ρ / 2) := by
          have := Real.log_le_sub_one_of_pos hLh; linarith
        rw [Real.log_rpow hLp] at h1
        have h2 : Real.log L ≤ 2 / ρ * L ^ (ρ / 2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; nlinarith
        calc Real.log L ≤ 2 / ρ * L ^ (ρ / 2) := h2
          _ ≤ K * L ^ (ρ / 2) := by gcongr; rw [hK]; have := Real.sqrt_nonneg 2; linarith
    have hMpos : 0 < max (Real.sqrt 𝔰) (Real.log L) := lt_of_lt_of_le hlpos (le_max_right _ _)
    have hlo' : c' * (L ^ (-(a * μ)) * Real.log L ^ (-(2 * a))) ≤
        c * max (L ^ (-a)) ((max (Real.sqrt 𝔰) (Real.log L) * Real.log L ^ 2) ^ (-a)) := by
      rw [hc', mul_assoc]
      gcongr c * ?_
      have hlg : Real.log L ^ (-(2 * a)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlL (by linarith)
      rcases min_cases 1 (ρ / 2) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [← hμ] at h; rw [h, mul_one]
        calc min 1 (K ^ (-a)) * (L ^ (-a) * Real.log L ^ (-(2 * a))) ≤ 1 * (L ^ (-a) * 1) := by
              gcongr
              · exact min_le_left _ _
          _ = L ^ (-a) := by ring
          _ ≤ _ := le_max_left _ _
      · rw [← hμ] at h; rw [h]
        refine le_trans ?_ (le_max_right _ _)
        have e2 : (K * L ^ (ρ / 2) * Real.log L ^ 2) ^ (-a) = K ^ (-a) * (L ^ (-(a * (ρ / 2))) * Real.log L ^ (-(2 * a))) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hLp.le, ← Real.rpow_natCast (Real.log L) 2, ← Real.rpow_mul hlpos.le]
          ring_nf
        calc min 1 (K ^ (-a)) * (L ^ (-(a * (ρ / 2))) * Real.log L ^ (-(2 * a)))
            ≤ K ^ (-a) * (L ^ (-(a * (ρ / 2))) * Real.log L ^ (-(2 * a))) := by gcongr; exact min_le_right _ _
          _ = (K * L ^ (ρ / 2) * Real.log L ^ 2) ^ (-a) := e2.symm
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
    -- pass to real numbers
    have hloR := (ENNReal.ofReal_le_ofReal hlo').trans (hlo L hL0')
    have hhiR := (hhi L hL0').trans (ENNReal.ofReal_le_ofReal hhi')
    have hRne : R L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhiR
    have hr1 : c' * (L ^ (-(a * μ)) * Real.log L ^ (-(2 * a))) ≤ (R L).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hRne).mp hloR
    have hr2 : (R L).toReal ≤ C * L ^ (-(a * μ)) := ENNReal.toReal_le_of_le_ofReal (by positivity) hhiR
    have hlo0 : 0 < c' * (L ^ (-(a * μ)) * Real.log L ^ (-(2 * a))) := by positivity
    have hr0 : 0 < (R L).toReal := lt_of_lt_of_le hlo0 hr1
    have g1 : Real.log (R L).toReal ≤ Real.log C - a * μ * Real.log L := by
      have := Real.log_le_log hr0 hr2
      rwa [Real.log_mul hC.ne' (by positivity), Real.log_rpow hLp, neg_mul] at this
    have g2 : Real.log c' - a * μ * Real.log L - 2 * a * Real.log (Real.log L) ≤ Real.log (R L).toReal := by
      have := Real.log_le_log hlo0 hr1
      rw [Real.log_mul hc'0.ne' (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_rpow hLp,
        Real.log_rpow hlpos] at this
      linarith
    constructor
    · rw [le_div_iff₀ hlpos, sub_mul, div_mul_cancel₀ _ hlpos.ne']; linarith
    · rw [div_le_iff₀ hlpos, add_mul, div_mul_cancel₀ _ hlpos.ne']; linarith
  -- squeeze
  have t1 : Tendsto (fun L => a * μ - Real.log C / Real.log L) atTop (𝓝 (a * μ)) := by
    have := (tendsto_const_nhds (x := Real.log C)).div_atTop Real.tendsto_log_atTop
    simpa using (tendsto_const_nhds (x := a * μ)).sub this
  have t2 : Tendsto (fun L => a * μ + (2 * a * Real.log (Real.log L) - Real.log c') / Real.log L) atTop (𝓝 (a * μ)) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 := h1.comp Real.tendsto_log_atTop
    have h3 := (tendsto_const_nhds (x := Real.log c')).div_atTop Real.tendsto_log_atTop
    have h4 : Tendsto (fun L => 2 * a * (Real.log (Real.log L) / Real.log L) - Real.log c' / Real.log L) atTop (𝓝 0) := by
      simpa using (h2.const_mul (2 * a)).sub h3
    have h5 := (tendsto_const_nhds (x := a * μ)).add h4
    rw [add_zero] at h5
    refine h5.congr fun L => ?_
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2
    (eventually_atTop.mpr ⟨max L₀ 3, fun L hL => (key L hL).1⟩) (eventually_atTop.mpr ⟨max L₀ 3, fun L hL => (key L hL).2⟩)

namespace Setup
variable {S : Setup}

/-- The `R_t^{src}(𝔰, e^{-L})` of the paper (modulus data). -/
noncomputable def RsrcM (U : Set (S.Γ × S.Γ)) {t : ℝ} (hts : t ≤ S.s) (𝔰 : ℕ) (L : ℝ) : ENNReal :=
  ⨅ (m : ℕ) (z : Fin m → S.Γ × S.Γ) (_ : (∀ i, z i ∈ U) ∧ (Finset.univ.image fun i => (z i).2).card ≤ 𝔰),
    minimaxRisk (emb hts '' S.KP) (Function.extend (emb hts) (dMZ z) 0) (Real.sqrt m * Real.exp (-L))

/-- The `R_t^{src}(𝔰, e^{-L})` of the paper (complex data). -/
noncomputable def RsrcC (U : Set (S.Γ × S.Γ)) {t : ℝ} (hts : t ≤ S.s) (𝔰 : ℕ) (L : ℝ) : ENNReal :=
  ⨅ (m : ℕ) (z : Fin m → S.Γ × S.Γ) (_ : (∀ i, z i ∈ U) ∧ (Finset.univ.image fun i => (z i).2).card ≤ 𝔰),
    minimaxRisk (emb hts '' S.KP) (Function.extend (emb hts) (dCZ z) 0) (Real.sqrt m * Real.exp (-L))

set_option maxHeartbeats 1000000 in
/-- **Last statement of cor:sources**: if `U` contains an open patch `V` and `𝔰 = ⌈L^ρ⌉`, then
`−log R^{src}/log L → a min{1, ρ/2}` (for both data maps). -/
theorem sources_limit (X : S.ExtR) {σΓ : Measure S.Γ} (hσΓ : SurfDens σΓ) {U V : Set (S.Γ × S.Γ)} (hVU : V ⊆ U)
    (hV : IsOpen V) (hVX : V ⊆ OffDiag S.Γ) (hVpos : 0 < (σΓ.prod σΓ) V)
    (h0 : (0 : E3) ∈ interior S.K) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {t : ℝ} (ht0 : 0 ≤ t) (hts : t < S.s)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun L => -Real.log (RsrcM U hts.le ⌈L ^ ρ⌉₊ L).toReal / Real.log L) atTop (𝓝 ((S.s - t) * min 1 (ρ / 2))) ∧
    Tendsto (fun L => -Real.log (RsrcC U hts.le ⌈L ^ ρ⌉₊ L).toReal / Real.log L) atTop (𝓝 ((S.s - t) * min 1 (ρ / 2))) := by
  obtain ⟨c, L₀, hc, HL⟩ := sources_lower_MC S h0 hσ hM ht0 hts
  have hne : S.KP.Nonempty := by
    obtain ⟨qp, qm, e1, -⟩ := examples_KP h0 hσ hM
    exact ⟨qp 0, (e1 0).1⟩
  obtain ⟨C, hC, HU⟩ := sources_upper X hσΓ hV hVX hVpos hne ht0 hts
  have ha : 0 < S.s - t := by linarith
  have hlogε : ∀ L : ℝ, Real.log (1 / Real.exp (-L)) = L := fun L => by rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have h𝔰1 : ∀ L : ℝ, 1 ≤ L → 1 ≤ ⌈L ^ ρ⌉₊ := fun L hL =>
    Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)))
  refine ⟨lim_of_bounds (L₀ := max L₀ 1) ha hρ hc hC _ (fun L hL => ?_) (fun L hL => ?_),
    lim_of_bounds (L₀ := max L₀ 1) ha hρ hc hC _ (fun L hL => ?_) (fun L hL => ?_)⟩
  · refine le_iInf fun m => le_iInf fun z => le_iInf fun hz => ?_
    exact (HL L ((le_max_left _ _).trans hL) _ (h𝔰1 L ((le_max_right _ _).trans hL)) m z (Or.inl hz.2)).1
  · have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    obtain ⟨m, z, z1, z2, -, z4, -⟩ := HU _ (h𝔰1 L hL1) (Real.exp (-L)) (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
    rw [hlogε, max_comm] at z4
    refine le_trans ?_ z4
    show RsrcM U hts.le ⌈L ^ ρ⌉₊ L ≤ _
    unfold RsrcM
    exact iInf_le_of_le m (iInf_le_of_le z (iInf_le_of_le ⟨fun i => hVU (z1 i), z2⟩ le_rfl))
  · refine le_iInf fun m => le_iInf fun z => le_iInf fun hz => ?_
    exact (HL L ((le_max_left _ _).trans hL) _ (h𝔰1 L ((le_max_right _ _).trans hL)) m z (Or.inl hz.2)).2
  · have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    obtain ⟨m, z, z1, z2, -, -, z5⟩ := HU _ (h𝔰1 L hL1) (Real.exp (-L)) (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
    rw [hlogε, max_comm] at z5
    refine le_trans ?_ z5
    show RsrcC U hts.le ⌈L ^ ρ⌉₊ L ≤ _
    unfold RsrcC
    exact iInf_le_of_le m (iInf_le_of_le z (iInf_le_of_le ⟨fun i => hVU (z1 i), z2⟩ le_rfl))

end Setup
end PaperVerify.IM8

#print axioms PaperVerify.IM8.lim_of_bounds
#print axioms PaperVerify.IM8.Setup.sources_limit
