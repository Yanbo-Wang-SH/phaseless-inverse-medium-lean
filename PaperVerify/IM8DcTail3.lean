import PaperVerify.IM8DcVar

/-!
# Outer support, tail and row decay (`ss:transmission`)

* `OutS g`: `g = 0` on `|x| < R/2`; `OutK D`: `D f` is always `OutS`;
* `tail_ann`: `ψ` supported in `B_b` and orthogonal to the first `m` orders of `H_b`, `g` with outer support ⇒
  `|(ψ,Vg)| ≤ C4^{-m}‖ψ‖‖g‖`;
* **`tail_bd`**: `φ = Σ s_c h_c + V(Kφ + e)`, `ψ ⟂ H_b` ⇒ `|(ψ, φ - VK_bφ)| ≤ C4^{-n}‖ψ‖‖(K-K_b)φ + e‖`;
* **`S_row`**: `|𝖲_{ac}| ≤ C4^{-l_a}`.
-/

open MeasureTheory Metric Set Matrix Filter Topology

namespace PaperVerify.IM8

def OutS {R : ℝ} (g : XR R) : Prop := ∀ᵐ x ∂(muR R), ‖x‖ < R / 2 → (g : E3 → ℂ) x = 0
def OutK {R : ℝ} (D : XR R →L[ℂ] XR R) : Prop := ∀ f, OutS (D f)

theorem OutS.add {R : ℝ} {f g : XR R} (hf : OutS f) (hg : OutS g) : OutS (f + g) := by
  filter_upwards [hf, hg, Lp.coeFn_add f g] with x h1 h2 h3 hx
  rw [h3, Pi.add_apply, h1 hx, h2 hx, add_zero]

theorem OutS.zero {R : ℝ} : OutS (0 : XR R) := by
  filter_upwards [Lp.coeFn_zero ℂ 2 (muR R)] with x h _
  rw [h]; rfl

theorem mulS_ae {s : ℝ} (hs : 3 / 2 < s) (R : ℝ) (A : Set E3) (f : shell s A) (g : XR R) :
    ((mulS hs R A f) g : E3 → ℂ) =ᵐ[muR R] fun x => iF f.1 x * (g : E3 → ℂ) x := by
  filter_upwards [mulOp_ae _ (iF_meas hs f.1) (iF_bd hs f.1) g] with x hx
  exact hx

theorem mulS_out {s : ℝ} (hs : 3 / 2 < s) {R : ℝ} {A : Set E3} (hA : ∀ z ∈ A, R / 2 ≤ ‖z‖) (f : shell s A) : OutK (mulS hs R A f) := by
  intro g
  filter_upwards [mulS_ae hs R A f g] with x hx hxR
  have h3 : iF f.1 x = 0 := f.2.2 x fun hxA => by have := hA x hxA; linarith
  rw [hx, h3, zero_mul]

namespace FM
variable (F : FM)

theorem tail_ann (hbR : F.b ≤ F.R / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (ψ : XR F.R), SupB F.b F.R ψ → (∀ a : WI m, pair (muR F.R) (F.hb' m a) ψ = 0) →
    ∀ g, OutS g → ‖pair (muR F.R) ψ (Vre F.k F.R g)‖ ≤ C * (1 / 4) ^ m * ‖ψ‖ * ‖g‖ := by
  obtain ⟨C, hC, H⟩ := F.tail_dual hbR
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = measureUnivNNReal (muR F.R) ^ ((2 : ENNReal).toReal)⁻¹ := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨W * C, by positivity, fun m ψ h1 h2 g hg => ?_⟩
  have hA : MeasurableSet {x : E3 | F.R / 2 ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have hm : MemLp ({x : E3 | F.R / 2 ≤ ‖x‖}.indicator (Vre F.k F.R ψ : E3 → ℂ)) 2 (muR F.R) := (Lp.memLp _).indicator (μ := muR F.R) hA.nullMeasurableSet
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : XR F.R, Φ = hm.toLp _ := ⟨_, rfl⟩
  have hΦa : (Φ : E3 → ℂ) =ᵐ[muR F.R] {x : E3 | F.R / 2 ≤ ‖x‖}.indicator (Vre F.k F.R ψ : E3 → ℂ) := by rw [hΦ]; exact MemLp.coeFn_toLp hm
  have hn : ‖Φ‖ ≤ W * (C * (1 / 4) ^ m * ‖ψ‖) := by
    rw [hW]
    refine Lp.norm_le_of_ae_bound (by positivity) ?_
    filter_upwards [hΦa, Vre_ae F.k F.R ψ, ae_restrict_mem measurableSet_ball] with x a1 a2 a3
    rw [a1]
    by_cases hx : F.R / 2 ≤ ‖x‖
    · rw [indicator_of_mem (by exact hx), a2]
      exact H m ψ h1 h2 x hx (by rw [mem_ball_zero_iff] at a3; exact a3.le)
    · rw [indicator_of_notMem (by exact hx), norm_zero]; positivity
  have he : pair (muR F.R) ψ (Vre F.k F.R g) = pair (muR F.R) Φ g := by
    rw [← Vre_symm, pair_apply, pair_apply]
    refine integral_congr_ae ?_
    filter_upwards [hΦa, hg] with x a1 a2
    rw [a1]
    by_cases hx : F.R / 2 ≤ ‖x‖
    · rw [indicator_of_mem (by exact hx)]
    · rw [a2 (not_le.mp hx), mul_zero, mul_zero]
  rw [he]
  refine (pair_le _ _ _).trans ?_
  calc ‖Φ‖ * ‖g‖ ≤ W * (C * (1 / 4) ^ m * ‖ψ‖) * ‖g‖ := by gcongr
    _ = _ := by ring

variable {F} {n : ℕ} {K Kb : XR F.R →L[ℂ] XR F.R}

/-- Functions with inner support and `h_c`. -/
theorem h_supB {ψ : XR F.R} (hψ : SupB F.b F.R ψ) (c : WI n) :
    pair (muR F.R) ψ (F.h n c) = (((Real.sqrt (alSq c.1 F.k F.R))⁻¹ * Real.sqrt (alSq c.1 F.k F.b) : ℝ) : ℂ) * pair (muR F.R) (F.hb' n c) ψ := by
  rw [Complex.ofReal_mul, mul_assoc, ← wav_hb hψ c, pair_symm, pair_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [F.h_ae n c] with x h1
  have h2 : (F.h n c : E3 → ℂ) x = ((Real.sqrt (alSq c.1 F.k F.R))⁻¹ * wav F.k c.1 (ph c.1 c.2) x : ℝ) := by rw [h1]; rfl
  rw [h2]; push_cast; ring

/-- The ratio is `≤ 3·4^{-l}`. -/
theorem al_small (hbR : F.b ≤ F.R / 100) (l : ℕ) : (Real.sqrt (alSq l F.k F.R))⁻¹ * Real.sqrt (alSq l F.k F.b) ≤ 3 * (1 / 4) ^ l := by
  have hR := F.hR
  have h1 := alSq_pos l F.hk hR F.hkR
  have h2 : 0 < Real.sqrt (alSq l F.k F.R) := Real.sqrt_pos.mpr h1
  have h3 := al_ratio l F.hk F.hb (by linarith : F.b ≤ F.R) F.hkR
  rw [inv_mul_le_iff₀ h2]
  have h4 : alSq l F.k F.b ≤ (3 * (1 / 4) ^ l * Real.sqrt (alSq l F.k F.R)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1.le]
    refine h3.trans ?_
    have h5 : (F.b / F.R) ^ (2 * l + 3) ≤ ((1 / 4 : ℝ) ^ l) ^ 2 := by
      have h6 : F.b / F.R ≤ 1 / 100 := by rw [div_le_iff₀ hR]; linarith
      have h7 : 0 ≤ F.b / F.R := div_nonneg F.hb.le hR.le
      calc (F.b / F.R) ^ (2 * l + 3) ≤ (1 / 4 : ℝ) ^ (2 * l + 3) := pow_le_pow_left₀ h7 (by linarith) _
        _ ≤ (1 / 4 : ℝ) ^ (2 * l) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = _ := by rw [← pow_mul, mul_comm]
    calc _ ≤ 9 * ((1 / 4 : ℝ) ^ l) ^ 2 * alSq l F.k F.R := by
          have h0 : 0 ≤ (F.b / F.R) ^ (2 * l + 3) := pow_nonneg (div_nonneg F.hb.le F.hR.le) _
          gcongr <;> first | norm_num | positivity | assumption
      _ = _ := by ring
  calc _ ≤ Real.sqrt ((3 * (1 / 4) ^ l * Real.sqrt (alSq l F.k F.R)) ^ 2) := Real.sqrt_le_sqrt h4
    _ = _ := by rw [Real.sqrt_sq (by positivity)]; ring

/-- The free part. -/
theorem free_part {φ e : XR F.R} (s : WI n → ℂ) (hφ : φ = ∑ c, s c • F.h n c + Vre F.k F.R (K φ + e)) :
    φ - Vre F.k F.R (Kb φ) = ∑ c, s c • F.h n c + Vre F.k F.R ((K - Kb) φ + e) := by
  conv_lhs => enter [1]; rw [hφ]
  rw [ContinuousLinearMap.sub_apply, map_add, map_add, map_sub]; abel

theorem tail_bd {C : ℝ} (hC : ∀ (m : ℕ) (ψ : XR F.R), SupB F.b F.R ψ → (∀ a : WI m, pair (muR F.R) (F.hb' m a) ψ = 0) →
      ∀ g, OutS g → ‖pair (muR F.R) ψ (Vre F.k F.R g)‖ ≤ C * (1 / 4) ^ m * ‖ψ‖ * ‖g‖)
    (hO : OutK (K - Kb)) {ψ φ e : XR F.R} (he : OutS e) (hψ : SupB F.b F.R ψ) (h0 : ∀ a : WI n, pair (muR F.R) (F.hb' n a) ψ = 0) (s : WI n → ℂ)
    (hφ : φ = ∑ c, s c • F.h n c + Vre F.k F.R (K φ + e)) :
    ‖pair (muR F.R) ψ (φ - Vre F.k F.R (Kb φ))‖ ≤ C * (1 / 4) ^ n * ‖ψ‖ * ‖(K - Kb) φ + e‖ := by
  rw [free_part s hφ, map_add, map_sum]
  have : ∑ c, pair (muR F.R) ψ (s c • F.h n c) = 0 := Finset.sum_eq_zero fun c _ => by erw [map_smul, h_supB hψ, h0, mul_zero, smul_zero]
  rw [this, zero_add]
  exact hC n ψ hψ h0 _ ((hO φ).add he)

/-- Orthogonality to low orders. -/
theorem hb_low {m : ℕ} (a : WI n) (hm : m < (a.1 : ℕ)) (c : WI m) : pair (muR F.R) (F.hb' m c) (F.hb' n a) = 0 := by
  have hcn : (c.1 : ℕ) < n + 1 := by have := c.1.2; have := a.1.2; omega
  obtain ⟨c', hc'⟩ : ∃ c' : WI n, c' = ⟨⟨c.1, hcn⟩, c.2⟩ := ⟨_, rfl⟩
  have h1 : F.hb' m c = F.hb' n c' := by rw [hc']; rfl
  rw [h1, hb_pair, ite_eq_right]
  intro h
  have h2 : (c'.1 : ℕ) = a.1 := by rw [h]
  have h3 : (c'.1 : ℕ) = c.1 := by rw [hc']
  have := c.1.2; omega

/-- **Row decay**. -/
theorem S_row (F : FM) (hbR : F.b ≤ F.R / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (K Kb : XR F.R →L[ℂ] XR F.R), KB F Kb → F.CG * ‖K‖ ≤ 1 / 2 → OutK (K - Kb) →
    ∀ a c : WI n, |SM F n K Kb a c| ≤ C * (1 / 4) ^ (a.1 : ℕ) := by
  obtain ⟨C, hC, H⟩ := F.tail_ann hbR
  have hCG := F.CG_pos
  refine ⟨3 + 4 * (C + ‖Vre F.k F.R‖) * (2 * F.CG⁻¹), by positivity, fun n K Kb hKb hK hO a c => ?_⟩
  have hKn : ‖K - Kb‖ ≤ F.CG⁻¹ := by
    have h1 : ‖K‖ ≤ F.CG⁻¹ * (1 / 2) := by rw [le_inv_mul_iff₀ hCG]; exact hK
    have h2 : ‖Kb‖ ≤ F.CG⁻¹ * (1 / 2) := by rw [le_inv_mul_iff₀ hCG]; exact hKb.half
    have := norm_sub_le K Kb; linarith
  have hψ : SupB F.b F.R (F.hb' n a) := hv_supB _ _ _ _
  have hn1 : ‖F.hb' n a‖ = 1 := (F.hb_on n).1 a
  -- `S = (h^b_a, U - VK_bU)`
  have e1 : pair (muR F.R) (F.Dd n Kb a) (F.Uc n K c) = pair (muR F.R) (F.hb' n a) (F.Uc n K c - Vre F.k F.R (Kb (F.Uc n K c))) := by
    rw [Dd, map_sub, map_sub, ContinuousLinearMap.sub_apply, hKb.symm, Vre_symm]
  have e2 : F.Uc n K c = ∑ d, (Pi.single c 1 : WI n → ℂ) d • F.h n d + Vre F.k F.R (K (F.Uc n K c) + 0) := by
    classical
    erw [Finset.sum_eq_single c (fun d _ hd => by erw [Pi.single_eq_of_ne hd, zero_smul]) (by simp), Pi.single_eq_same, one_smul, add_zero]
    exact Uc_eq hK c
  rw [free_part _ e2, add_zero, map_add, map_sum] at e1
  have hU := Uc_norm hK (n := n) c
  have hgn : ‖(K - Kb) (F.Uc n K c)‖ ≤ F.CG⁻¹ * 2 := ((K - Kb).le_opNorm _).trans (by gcongr)
  have t1 : ‖∑ d, pair (muR F.R) (F.hb' n a) ((Pi.single c 1 : WI n → ℂ) d • F.h n d)‖ ≤ 3 * (1 / 4) ^ (a.1 : ℕ) := by
    classical
    erw [Finset.sum_eq_single c (fun d _ hd => by erw [Pi.single_eq_of_ne hd, zero_smul, map_zero]) (by simp), Pi.single_eq_same, one_smul, h_supB hψ, hb_pair]
    by_cases h : c = a
    · rw [ite_eq_left h, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity), h]; exact al_small hbR _
    · rw [ite_eq_right h, mul_zero, norm_zero]; positivity
  have t2 : ‖pair (muR F.R) (F.hb' n a) (Vre F.k F.R ((K - Kb) (F.Uc n K c)))‖ ≤ 4 * (C + ‖Vre F.k F.R‖) * (1 / 4) ^ (a.1 : ℕ) * (F.CG⁻¹ * 2) := by
    rcases Nat.eq_zero_or_pos (a.1 : ℕ) with h0 | h0
    · refine (pair_le _ _ _).trans ?_
      rw [hn1, one_mul, h0, pow_zero, mul_one]
      calc _ ≤ ‖Vre F.k F.R‖ * (F.CG⁻¹ * 2) := ((Vre F.k F.R).le_opNorm _).trans (by gcongr)
        _ ≤ 4 * (C + ‖Vre F.k F.R‖) * (F.CG⁻¹ * 2) := by gcongr; have := norm_nonneg (Vre F.k F.R); linarith
    · obtain ⟨m, hm⟩ : ∃ m, (a.1 : ℕ) = m + 1 := ⟨(a.1 : ℕ) - 1, by omega⟩
      refine (H m _ hψ (hb_low a (by omega)) _ (hO _)).trans ?_
      rw [hn1, mul_one, hm, pow_succ]
      calc _ ≤ C * (1 / 4) ^ m * (F.CG⁻¹ * 2) := by gcongr
        _ ≤ (C + ‖Vre F.k F.R‖) * (1 / 4) ^ m * (F.CG⁻¹ * 2) := by gcongr; have := norm_nonneg (Vre F.k F.R); linarith
        _ = _ := by ring
  have h3 : |SM F n K Kb a c| ≤ ‖pair (muR F.R) (F.Dd n Kb a) (F.Uc n K c)‖ := Complex.abs_re_le_norm _
  rw [e1] at h3
  refine h3.trans ((norm_add_le _ _).trans ?_)
  calc _ ≤ 3 * (1 / 4) ^ (a.1 : ℕ) + 4 * (C + ‖Vre F.k F.R‖) * (1 / 4) ^ (a.1 : ℕ) * (F.CG⁻¹ * 2) := add_le_add t1 t2
    _ = _ := by ring

/-- **The jet of the tail**: `T_i = (q_a^⊥, Ψ_i - VK_bΨ_i)`. -/
theorem tail_jets (F : FM) (hbR : F.b ≤ F.R / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (K Kb D : XR F.R →L[ℂ] XR F.R), KB F Kb → F.CG * ‖K‖ ≤ 1 / 4 → OutK (K - Kb) → OutK D →
    ∀ a b : WI n, ‖pair (muR F.R) (F.qp n Kb a) (F.Psi n K b - Vre F.k F.R (Kb (F.Psi n K b)))‖ ≤ C * ((n : ℝ) + 1) ^ 4 * (1 / 4) ^ n ∧
      ‖pair (muR F.R) (F.qp n Kb a) (F.RG n K (D (F.Psi n K b)) - Vre F.k F.R (Kb (F.RG n K (D (F.Psi n K b)))))‖ ≤ C * ((n : ℝ) + 1) ^ 4 * (1 / 4) ^ n * ‖D‖ ∧
      ‖pair (muR F.R) (F.qp n Kb a) (F.RG n K (D (F.RG n K (D (F.Psi n K b)))) - Vre F.k F.R (Kb (F.RG n K (D (F.RG n K (D (F.Psi n K b)))))))‖ ≤
        C * ((n : ℝ) + 1) ^ 4 * (1 / 4) ^ n * ‖D‖ ^ 2 := by
  obtain ⟨C, hC, H⟩ := F.tail_ann hbR
  have hCG := F.CG_pos
  refine ⟨64 * C * (1 + F.CG + F.CG⁻¹), by positivity, fun n K Kb D hKb hK4 hO hD a b => ?_⟩
  have hK : F.CG * ‖K‖ ≤ 1 / 2 := hK4.trans (by norm_num)
  have hKn : ‖K - Kb‖ ≤ F.CG⁻¹ := by
    have h1 : ‖K‖ ≤ F.CG⁻¹ * (1 / 2) := by rw [le_inv_mul_iff₀ hCG]; exact hK
    have h2 : ‖Kb‖ ≤ F.CG⁻¹ * (1 / 2) := by rw [le_inv_mul_iff₀ hCG]; exact hKb.half
    have := norm_sub_le K Kb; linarith
  have hq := qp_norm hKb (n := n) a
  -- equations of the form `G(Kφ+e)`
  have G1 : ∀ (s : WI n → ℂ) (φ e : XR F.R), φ = ∑ c, s c • F.h n c + F.Gn n (K φ + e) → ∃ s' : WI n → ℂ, φ = ∑ c, s' c • F.h n c + Vre F.k F.R (K φ + e) := by
    intro s φ e h
    refine ⟨fun c => s c + F.iO n c * F.hp n c (K φ + e), ?_⟩
    conv_lhs => rw [h, Gn_ap]
    simp only [add_smul, Finset.sum_add_distrib]; abel
  have key : ∀ (φ e : XR F.R) (s : WI n → ℂ), OutS e → φ = ∑ c, s c • F.h n c + F.Gn n (K φ + e) →
      ‖pair (muR F.R) (F.qp n Kb a) (φ - Vre F.k F.R (Kb φ))‖ ≤ C * (1 / 4) ^ n * (4 * ((n : ℝ) + 1) ^ 4) * (F.CG⁻¹ * ‖φ‖ + ‖e‖) := by
    intro φ e s he h
    obtain ⟨s', h'⟩ := G1 s φ e h
    refine (tail_bd H hO he (qp_supB hKb a) (qp_perp hKb a) s' h').trans ?_
    have h1 : ‖(K - Kb) φ + e‖ ≤ F.CG⁻¹ * ‖φ‖ + ‖e‖ := (norm_add_le _ _).trans (by gcongr; exact ((K - Kb).le_opNorm _).trans (by gcongr))
    gcongr
  obtain ⟨p, hp⟩ : ∃ p, p = F.Psi n K b := ⟨_, rfl⟩
  have hpn : ‖p‖ ≤ 2 := by rw [hp]; exact Psi_norm hK b
  have hRG := RG_norm (n := n) hK
  have hRGe : ∀ e, F.RG n K e = ∑ c, (0 : WI n → ℂ) c • F.h n c + F.Gn n (K (F.RG n K e) + e) := by
    intro e
    have := (ivO_spec (GK_half (n := n) hK)).1 (F.Gn n e)
    rw [sub_eq_iff_eq_add] at this
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    rw [map_add, add_comm]; exact this
  rw [← hp]
  have hD1 : ‖D p‖ ≤ ‖D‖ * 2 := (D.le_opNorm _).trans (by gcongr)
  have hP1 : ‖F.RG n K (D p)‖ ≤ 2 * F.CG * (‖D‖ * 2) := ((F.RG n K).le_opNorm _).trans (by gcongr)
  have hD2 : ‖D (F.RG n K (D p))‖ ≤ ‖D‖ * (2 * F.CG * (‖D‖ * 2)) := (D.le_opNorm _).trans (by gcongr)
  have hP2 : ‖F.RG n K (D (F.RG n K (D p)))‖ ≤ 2 * F.CG * (‖D‖ * (2 * F.CG * (‖D‖ * 2))) := ((F.RG n K).le_opNorm _).trans (by gcongr)
  have hci : F.CG⁻¹ * F.CG = 1 := inv_mul_cancel₀ hCG.ne'
  have hw : 0 ≤ C * (1 / 4) ^ n * (4 * ((n : ℝ) + 1) ^ 4) := by positivity
  have hDn := norm_nonneg D
  have hinv : 0 < F.CG⁻¹ := inv_pos.mpr hCG
  refine ⟨?_, ?_, ?_⟩
  · refine (key p 0 (Pi.single b 1) OutS.zero ?_).trans ?_
    · classical
      erw [Finset.sum_eq_single b (fun d _ hd => by erw [Pi.single_eq_of_ne hd, zero_smul]) (by simp), Pi.single_eq_same, one_smul, add_zero, hp]
      exact Psi_eq hK b
    · rw [norm_zero, add_zero]
      calc _ ≤ C * (1 / 4) ^ n * (4 * ((n : ℝ) + 1) ^ 4) * (16 * (1 + F.CG + F.CG⁻¹)) := by
            first
              | (refine mul_le_mul_of_nonneg_left ?_ hw; nlinarith)
              | (gcongr; nlinarith)
        _ = _ := by ring
  · refine (key _ (D p) 0 (hD _) (hRGe _)).trans ?_
    calc _ ≤ C * (1 / 4) ^ n * (4 * ((n : ℝ) + 1) ^ 4) * (16 * (1 + F.CG + F.CG⁻¹) * ‖D‖) := by
          gcongr
          calc F.CG⁻¹ * ‖F.RG n K (D p)‖ + ‖D p‖ ≤ F.CG⁻¹ * (2 * F.CG * (‖D‖ * 2)) + ‖D‖ * 2 := by gcongr
            _ = (F.CG⁻¹ * F.CG) * (4 * ‖D‖) + ‖D‖ * 2 := by ring
            _ = 6 * ‖D‖ := by rw [hci]; ring
            _ ≤ _ := by gcongr; linarith
      _ = _ := by ring
  · refine (key _ (D (F.RG n K (D p))) 0 (hD _) (hRGe _)).trans ?_
    calc _ ≤ C * (1 / 4) ^ n * (4 * ((n : ℝ) + 1) ^ 4) * (16 * (1 + F.CG + F.CG⁻¹) * ‖D‖ ^ 2) := by
          gcongr
          calc F.CG⁻¹ * ‖F.RG n K (D (F.RG n K (D p)))‖ + ‖D (F.RG n K (D p))‖ ≤
                F.CG⁻¹ * (2 * F.CG * (‖D‖ * (2 * F.CG * (‖D‖ * 2)))) + ‖D‖ * (2 * F.CG * (‖D‖ * 2)) := by gcongr
            _ = (F.CG⁻¹ * F.CG) * (8 * F.CG * ‖D‖ ^ 2) + 4 * F.CG * ‖D‖ ^ 2 := by ring
            _ = 12 * F.CG * ‖D‖ ^ 2 := by rw [hci]; ring
            _ ≤ (16 * (1 + F.CG + F.CG⁻¹)) * ‖D‖ ^ 2 := by
              have := F.CG_pos; have : 0 ≤ F.CG⁻¹ := by positivity
              gcongr <;> linarith
      _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.S_row
#print axioms PaperVerify.IM8.FM.tail_jets
