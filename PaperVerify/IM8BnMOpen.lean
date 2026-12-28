import PaperVerify.IM8BnMPatch
import PaperVerify.IM8BnMLine

/-!
# lem:born-stab, step 1 (`Ṁ_U`): Hölder bound for `Ẇ` on `Γ²`

* `m_open`: applying `mline` along chords (`chord_fam`) gives `|Ẇ|² ≤ Cδ^β` on some nonempty open set;
* `mlocal_W`: local propagation of `|Ẇ|²` (at any point, `Hd_pull`);
* **`m_holder`**: `|Ẇ|² ≤ Cδ^β` for every `MObs` and every point of `Γ²` (in the paper, step 3 of the proof of
  th:phase propagates this bound to `Γ²`).
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

theorem re_phase (k r : ℝ) (W : ℂ) :
    (Complex.exp (-(Complex.I * k * (r : ℂ))) * W).re = Real.cos (k * r) * W.re + Real.sin (k * r) * W.im := by
  have e : -(Complex.I * k * (r : ℂ)) = ((-(k * r) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg]
  ring

namespace Setup
variable {S : Setup} {σ : Measure S.Γ} {μ₀ : ℝ}

noncomputable def MObs.Hw (o : S.MObs σ μ₀) (x : S.Γ × S.Γ) : ℝ := S.Hd o.q1 o.q2 x

theorem mlocal_W (T : Set (S.MObs σ μ₀)) : ∀ x : S.Γ × S.Γ,
    ∃ W : Set (S.Γ × S.Γ), IsOpen W ∧ x ∈ W ∧ ∀ V : Set (S.Γ × S.Γ), IsOpen V → V ⊆ W → V.Nonempty →
      Good MObs.Hw MObs.δ T V → Good MObs.Hw MObs.δ T W := by
  rintro ⟨x1, x2⟩
  obtain ⟨c1⟩ := S.hΓ.chart x1 x1.2
  obtain ⟨c2⟩ := S.hΓ.chart x2 x2.2
  obtain ⟨r, hr, r1, r2, Λ, hΛ, f, hd, hb, hv⟩ := S.Hd_pull c1 c2 x1.2 x2.2
  refine ⟨psi c1 c2 x1.2 x2.2 '' ball 0 (r / 2),
    psi_open c1 c2 _ _ (by linarith) (by linarith) (by linarith),
    ⟨0, mem_ball_self (by linarith), psi_zero c1 c2 _ _⟩, fun V hVo hVW hVn hV => ?_⟩
  exact box_localProp (H := MObs.Hw) (δ := MObs.δ) (fun o => ⟨o.h0, o.h1⟩) hr hΛ
    (psi_cont c1 c2 x1.2 x2.2 hr r1 r2) (f := fun o => f o.q1 o.q2) (fun o => hd _ _)
    (fun o => hb _ _) (fun o => hv _ _) hVo hVW hVn hV

/-- The initial open set. -/
theorem m_open (hσ : SurfDens σ) (hμ₀ : 0 < μ₀) :
    ∃ V : Set (S.Γ × S.Γ), IsOpen V ∧ V.Nonempty ∧
      Good (MObs.Hw (S := S) (σ := σ) (μ₀ := μ₀)) MObs.δ univ V := by
  obtain ⟨p0, hp0⟩ := S.hΓ.conn.nonempty
  obtain ⟨c⟩ := S.hΓ.chart p0 hp0
  obtain ⟨h, ρ, m, B, hh, hρ, hhρ, hm, hB, hch⟩ := chord_fam c
  obtain ⟨r0, hr0, hr0c, -, Λ', hΛ', hW⟩ := S.Wd_pullW c c hp0 hp0
  have hk := S.hk
  set h1 := min h (r0 / 2)
  have hh1 : 0 < h1 := lt_min hh (by linarith)
  set ρ1 := min ρ (r0 / 2)
  have hρ1 : 0 < ρ1 := lt_min hρ (by linarith)
  have hs1 : h1 + ρ1 ≤ r0 := by
    have := min_le_right h (r0 / 2); have := min_le_right ρ (r0 / 2); simp only [h1, ρ1]; linarith
  obtain ⟨a, ha, a1, a2⟩ : ∃ a > 0, 8 * a ≤ ρ1 ∧ S.k * (B * (2 * a)) ≤ 1 := by
    set a := min (ρ1 / 8) (1 / (S.k * B * 2))
    have l1 : a ≤ ρ1 / 8 := min_le_left _ _
    have l2 : a ≤ 1 / (S.k * B * 2) := min_le_right _ _
    refine ⟨a, lt_min (by positivity) (by positivity), by linarith, ?_⟩
    rw [le_div_iff₀ (by positivity)] at l2; linarith
  -- the compact set `E`
  set KE : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    closedBall 0 (h1 / 2) ×ˢ (closedBall 0 (7 * a / 2) ∩ {w | 3 * a ≤ ‖w‖})
  have hKE : IsCompact KE := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
  set e : (Fin 2 → ℝ) × (Fin 2 → ℝ) → S.Γ × S.Γ := fun x => (c.phiS hp0 (x.1 + x.2), c.phiS hp0 x.1)
  have hKb : ∀ x ∈ KE, x.1 + x.2 ∈ ball (0 : Fin 2 → ℝ) c.r ∧ x.1 ∈ ball (0 : Fin 2 → ℝ) c.r := by
    rintro ⟨p, w⟩ ⟨hp, hw, -⟩
    rw [mem_closedBall_zero_iff] at hp hw
    simp only at hp hw
    rw [mem_ball_zero_iff, mem_ball_zero_iff]
    have := norm_add_le p w
    have := min_le_left h (r0 / 2); have := min_le_left ρ (r0 / 2)
    exact ⟨by simp only; linarith, by simp only; linarith⟩
  have hE : IsCompact (e '' KE) := by
    refine hKE.image_of_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact (c.phiS_cont hp0).comp (continuous_fst.add continuous_snd).continuousOn fun x hx => (hKb x hx).1
    · exact (c.phiS_cont hp0).comp continuous_fst.continuousOn fun x hx => (hKb x hx).2
  have hEX : e '' KE ⊆ OffDiag S.Γ := by
    rintro _ ⟨x, hx, rfl⟩ heq
    have h2 := c.phiS_inj hp0 (hKb x hx).1 (hKb x hx).2 heq
    have h3 : x.2 = 0 := by simpa using h2
    have h4 : 3 * a ≤ ‖x.2‖ := hx.2.2
    rw [h3, norm_zero] at h4; linarith
  obtain ⟨CE, βE, hβE, hHE⟩ := m_patch (S := S) hσ hμ₀ hE hEX
  obtain ⟨C, β, hβ, hline⟩ := mline (k := S.k) (ρ := ρ1) (a := a) (m := m) (B := B) (Λ := Λ')
    (K := Real.sqrt |CE|) ha (by linarith) hk hm hB hΛ' (Real.sqrt_nonneg _) a2
  -- the core estimate
  have key : ∀ o : S.MObs σ μ₀, ∀ p w : Fin 2 → ℝ, ‖p‖ ≤ h1 / 2 → a ≤ ‖w‖ → ‖w‖ ≤ 2 * a →
      ‖S.Wd (o.q1.1 - o.q2.1) (embC (c.phiS hp0 (p + w) : E3)) (embC (c.phiS hp0 p : E3))‖ ≤
        C * (o.δ ^ (βE / 2)) ^ β := by
    intro o p w hp hw1 hw2
    have hw0 : 0 < ‖w‖ := ha.trans_le hw1
    set v := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := by
      simp only [v]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
    have hwv : ‖w‖ • v = w := by simp only [v]; rw [smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]
    have hph1 : ‖p‖ < h1 := by linarith
    obtain ⟨s, hsd, hsb, hsr⟩ := hch p v (hph1.trans_le (min_le_left _ _)) hv
    have sub1 : ball (0 : ℂ) ρ1 ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
    choose! t ht using hsr
    have hlnb : ∀ u ∈ ball (0 : ℂ) ρ1, ln p v u ∈ ball (0 : Fin 4 → ℂ) r0 := fun u hu =>
      ln_ball hph1 hv hs1 hρ1 hu
    set f : (Fin 4 → ℂ) → ℂ := fun z => S.Wd (o.q1.1 - o.q2.1) (chi2 c c z).1 (chi2 c c z).2
    have hre := reim_props hr0 (hW o.q1 o.q2).1 (hW o.q1 o.q2).2
    have hld : ∀ {g : (Fin 4 → ℂ) → ℂ}, DifferentiableOn ℂ g (ball 0 r0) →
        DifferentiableOn ℂ (fun u => g (ln p v u)) (ball 0 ρ1) := fun hg =>
      hg.comp (ln_diff p v).differentiableOn hlnb
    have hrb : ∀ u : ℝ, |u| < ρ1 → lnR p v u ∈ ball (0 : Fin 4 → ℝ) r0 := fun u hu => by
      have h2 := hlnb u (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs])
      rw [ln_real, mem_ball_zero_iff, cpx_norm] at h2
      exact mem_ball_zero_iff.mpr h2
    set pt : ℝ → S.Γ × S.Γ := fun u => (c.phiS hp0 (p + u • v), c.phiS hp0 p)
    set Wp : ℝ → ℂ := fun u => S.Wd (o.q1.1 - o.q2.1) (embC (pt u).1) (embC (pt u).2)
    have hfpt : ∀ u : ℝ, |u| < ρ1 → f (cpx (lnR p v u)) = Wp u := by
      intro u hu
      show S.Wd (o.q1.1 - o.q2.1) (chi2 c c (cpx (lnR p v u))).1 (chi2 c c (cpx (lnR p v u))).2 = _
      rw [chi2_real c c hp0 hp0 hr0 hr0c hr0c (hrb u hu)]
      have : psi c c hp0 hp0 (lnR p v u) = pt u := by
        simp only [psi, pt]; rw [lnR_sp1, lnR_sp2]
      rw [this]
    have hmem : ∀ u : ℝ, |u| < ρ1 → p + u • v ∈ ball (0 : Fin 2 → ℝ) c.r := fun u hu => by
      rw [mem_ball_zero_iff]
      have := norm_add_le p (u • v)
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs] at this
      have := min_le_left h (r0 / 2); have := min_le_left ρ (r0 / 2)
      linarith
    have hpm : p ∈ ball (0 : Fin 2 → ℝ) c.r := by
      rw [mem_ball_zero_iff]; have := min_le_left h (r0 / 2); have := min_le_left ρ (r0 / 2); linarith
    have hdist : ∀ u : ℝ, |u| < ρ1 → |u| * t u = ‖((pt u).1 : E3) - (pt u).2‖ := by
      intro u hu
      rw [(ht u (hu.trans_le (min_le_left _ _))).2.2]
      simp only [pt]
      rw [c.phiS_val hp0 (hmem u hu), c.phiS_val hp0 hpm]
    have hδb : 0 ≤ o.δ ^ (βE / 2) := Real.rpow_nonneg o.h0 _
    have hδ1 : o.δ ^ (βE / 2) ≤ 1 := Real.rpow_le_one o.h0 o.h1 (by positivity)
    have hfin := hline s (fun u => reE f (ln p v u)) (fun u => imE f (ln p v u)) t
      (fun u => (Wp u).re) (fun u => (Wp u).im) (o.δ ^ (βE / 2)) hδb hδ1
      (hsd.mono sub1) (hld hre.1) (hld hre.2.1) (fun u hu => ?_) (fun u hu => ?_) (fun u hu1 hu2 => ?_)
      ‖w‖ ⟨hw1, hw2⟩
    · have e1 : pt ‖w‖ = (c.phiS hp0 (p + w), c.phiS hp0 p) := by simp only [pt]; rw [hwv]
      have h5 : ‖Wp ‖w‖‖ ≤ |(Wp ‖w‖).re| + |(Wp ‖w‖).im| := Complex.norm_le_abs_re_add_abs_im _
      have h6 : Wp ‖w‖ = S.Wd (o.q1.1 - o.q2.1) (embC (c.phiS hp0 (p + w) : E3))
          (embC (c.phiS hp0 p : E3)) := by simp only [Wp]; rw [e1]
      rw [← h6]; exact h5.trans hfin
    · have h2 := hlnb u hu
      have b1 := hre.2.2.1 _ h2
      exact ⟨hsb u (sub1 hu), b1.1, b1.2⟩
    · obtain ⟨t1, t2, -⟩ := ht u (hu.trans_le (min_le_left _ _))
      have r1 := hre.2.2.2 (lnR p v u)
      rw [← ln_real] at r1
      have g1 := hfpt u hu
      rw [← ln_real] at g1
      refine ⟨t1, t2, r1.1.trans ?_, r1.2.trans ?_⟩
      · exact congrArg (fun z : ℂ => ((z.re : ℝ) : ℂ)) g1
      · exact congrArg (fun z : ℂ => ((z.im : ℝ) : ℂ)) g1
    · have hu : |u| < ρ1 := by linarith
      have hin : pt u ∈ e '' KE := by
        refine ⟨(p, u • v), ⟨mem_closedBall_zero_iff.mpr hp, mem_closedBall_zero_iff.mpr ?_, ?_⟩, ?_⟩
        · show ‖u • v‖ ≤ _
          rw [norm_smul, hv, mul_one]; exact hu2
        · show 3 * a ≤ ‖u • v‖
          rw [norm_smul, hv, mul_one]; exact hu1
        · rfl
      have hM := hHE o _ hin
      have eM : S.Mfun o.q1 o.q2 (pt u) =
          Real.cos (S.k * (|u| * t u)) * (Wp u).re + Real.sin (S.k * (|u| * t u)) * (Wp u).im := by
        rw [hdist u hu, ← re_phase]; rfl
      rw [← eM]
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs] at hM
      have h7 : |S.Mfun o.q1 o.q2 (pt u)| ^ 2 ≤ |CE| * o.δ ^ βE :=
        hM.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg o.h0 _))
      have h8 : Real.sqrt (|CE| * o.δ ^ βE) = Real.sqrt |CE| * o.δ ^ (βE / 2) := by
        rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow (o.δ ^ βE), ← Real.rpow_mul o.h0]
        ring_nf
      rw [← h8]
      have := Real.abs_le_sqrt h7
      rwa [abs_abs] at this
  -- the open set
  set ε := min (a / 8) (h1 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεa : ε ≤ a / 8 := min_le_left _ _
  have hεh : ε ≤ h1 / 2 := min_le_right _ _
  set w0 : Fin 2 → ℝ := fun _ => 3 * a / 2
  have hw0 : ‖w0‖ = 3 * a / 2 := by
    simp only [w0]; rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hcr : h1 ≤ c.r := by
    have := min_le_left h (r0 / 2); linarith
  have s1 : ball w0 ε ⊆ ball (0 : Fin 2 → ℝ) c.r := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    have := norm_add_le (x - w0) w0
    rw [sub_add_cancel, hw0] at this
    have := min_le_left ρ (r0 / 2); have := min_le_left h (r0 / 2)
    linarith
  have s2 : ball (0 : Fin 2 → ℝ) ε ⊆ ball 0 c.r := ball_subset_ball (by linarith)
  refine ⟨(c.phiS hp0 '' ball w0 ε) ×ˢ (c.phiS hp0 '' ball 0 ε),
    (c.phiS_open hp0 s1 isOpen_ball).prod (c.phiS_open hp0 s2 isOpen_ball),
    ⟨(c.phiS hp0 w0, c.phiS hp0 0), ⟨w0, mem_ball_self hε, rfl⟩, ⟨0, mem_ball_self hε, rfl⟩⟩,
    C ^ 2, βE * β, mul_pos hβE hβ, ?_⟩
  rintro o - ⟨_, _⟩ ⟨⟨p', hp', rfl⟩, ⟨p, hp, rfl⟩⟩
  rw [mem_ball, dist_eq_norm] at hp'
  rw [mem_ball_zero_iff] at hp
  have n1 : ‖(p' - p) - w0‖ ≤ 2 * ε := by
    have := norm_sub_le (p' - w0) p
    rw [show p' - p - w0 = p' - w0 - p by abel]; linarith
  have n2 := abs_norm_sub_norm_le (p' - p) w0
  rw [hw0] at n2
  have n3 := abs_le.mp (n2.trans n1)
  have hk2 := key o p (p' - p) (by linarith) (by linarith [n3.1]) (by linarith [n3.2])
  rw [add_sub_cancel] at hk2
  show |S.Hd o.q1 o.q2 _| ≤ _
  have e2 : ((o.δ ^ (βE / 2)) ^ β) ^ 2 = o.δ ^ (βE * β) := by
    rw [← Real.rpow_mul o.h0, ← Real.rpow_natCast, ← Real.rpow_mul o.h0]; ring_nf
  unfold Setup.Hd
  rw [abs_of_nonneg (sq_nonneg _)]
  calc _ ≤ (C * (o.δ ^ (βE / 2)) ^ β) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk2 2
    _ = C ^ 2 * ((o.δ ^ (βE / 2)) ^ β) ^ 2 := by ring
    _ = _ := by rw [e2]

/-- **lem:born-stab, step 1 (`Ṁ_U`)**: `|Ẇ|² ≤ Cδ^β` on `Γ²`. -/
theorem m_holder (hσ : SurfDens σ) (hμ₀ : 0 < μ₀) :
    ∃ C β : ℝ, 0 < β ∧ ∀ o : S.MObs σ μ₀, ∀ x, |S.Hd o.q1 o.q2 x| ≤ C * o.δ ^ β := by
  haveI : CompactSpace S.Γ := isCompact_iff_compactSpace.mp S.hΓ.compact
  haveI : ConnectedSpace S.Γ := isConnected_iff_connectedSpace.mp S.hΓ.conn
  obtain ⟨V, hVo, ⟨v, hv⟩, hVg⟩ := m_open (S := S) (σ := σ) hσ hμ₀
  have hδ : ∀ o : S.MObs σ μ₀, 0 ≤ o.δ ∧ o.δ ≤ 1 := fun o => ⟨o.h0, o.h1⟩
  obtain ⟨C, β, hβ, h⟩ := good_on_open hδ isPreconnected_univ (fun y _ => mlocal_W univ y)
    ⟨V, hVo, ⟨v, mem_univ v, hv⟩, hVg⟩ isCompact_univ (subset_univ _)
  exact ⟨C, β, hβ, fun o x => h o (mem_univ o) x (mem_univ x)⟩

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.m_holder
