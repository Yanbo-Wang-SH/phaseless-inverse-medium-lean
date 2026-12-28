import PaperVerify.IM8PatchFull
import PaperVerify.IM8ChordFam
import PaperVerify.IM8PhaseLine
import PaperVerify.IM8PhaseGlobal
import PaperVerify.IM8Chord

/-!
# th:phase, full form

* `phase_open`: Steps 1 and 2; there is a nonempty open set `V ⊆ Γ²` on which `|W₁−W₂| ≤ Cδ^β`
  (uniformly in the observations);
* **`th_phase_full`**: th:phase, `‖W₁−W₂‖_{L^∞(Γ²)} ≤ Cδ^θ`, `0 < θ < 1`, `δ = ‖|G₁|−|G₂|‖_{L²(U)}`,
  with no unproved hypotheses.
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal ComplexConjugate BoundedContinuousFunction

namespace PaperVerify.IM8

/-- `u ↦ (p+uv, p) ∈ ℂ⁴`. -/
noncomputable def ln (p v : Fin 2 → ℝ) (u : ℂ) : Fin 4 → ℂ :=
  Fin.append (cpx p + u • cpx v) (cpx p)

theorem ln_sp1 (p v : Fin 2 → ℝ) (u : ℂ) : sp1 (ln p v u) = cpx p + u • cpx v := by
  funext i; exact Fin.append_left _ _ i
theorem ln_sp2 (p v : Fin 2 → ℝ) (u : ℂ) : sp2 (ln p v u) = cpx p := by
  funext i; exact Fin.append_right _ _ i

theorem ln_ball {p v : Fin 2 → ℝ} {h ρ r : ℝ} (hp : ‖p‖ < h) (hv : ‖v‖ = 1) (hr : h + ρ ≤ r) (hρ : 0 < ρ)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) ρ) : ln p v u ∈ ball (0 : Fin 4 → ℂ) r := by
  have hr0 : 0 < r := by linarith [norm_nonneg p]
  rw [mem_ball_zero_iff] at hu
  rw [sp_ball hr0, ln_sp1, ln_sp2, mem_ball_zero_iff, mem_ball_zero_iff, cpx_norm]
  have h1 := norm_add_le (cpx p) (u • cpx v)
  rw [norm_smul, cpx_norm, cpx_norm, hv, mul_one] at h1
  exact ⟨by linarith, by linarith⟩

theorem ln_diff (p v : Fin 2 → ℝ) : Differentiable ℂ (ln p v) := by
  rw [differentiable_pi]
  intro i
  refine Fin.addCases (m := 2) (n := 2) (motive := fun i => Differentiable ℂ fun u => ln p v u i)
    (fun j => ?_) (fun j => ?_) i
  · have : (fun u => ln p v u (Fin.castAdd 2 j)) = fun u => cpx p j + u * cpx v j := by
      funext u; exact congrFun (ln_sp1 p v u) j
    rw [this]; fun_prop
  · have : (fun u => ln p v u (Fin.natAdd 2 j)) = fun _ => cpx p j := by
      funext u; exact congrFun (ln_sp2 p v u) j
    rw [this]; fun_prop

/-- Real points. -/
def lnR (p v : Fin 2 → ℝ) (u : ℝ) : Fin 4 → ℝ := Fin.append (p + u • v) p

theorem lnR_sp1 (p v : Fin 2 → ℝ) (u : ℝ) : sp1 (lnR p v u) = p + u • v := by
  funext i; exact Fin.append_left _ _ i
theorem lnR_sp2 (p v : Fin 2 → ℝ) (u : ℝ) : sp2 (lnR p v u) = p := by
  funext i; exact Fin.append_right _ _ i

theorem ln_real (p v : Fin 2 → ℝ) (u : ℝ) : ln p v u = cpx (lnR p v u) := by
  funext i
  refine Fin.addCases (m := 2) (n := 2) (motive := fun i => ln p v u i = cpx (lnR p v u) i)
    (fun j => ?_) (fun j => ?_) i
  · have h1 := congrFun (ln_sp1 p v u) j
    have h2 := congrFun (lnR_sp1 p v u) j
    simp only [sp1] at h1 h2
    rw [h1]; simp only [cpx]; rw [h2]; simp [cpx]
  · have h1 := congrFun (ln_sp2 p v u) j
    have h2 := congrFun (lnR_sp2 p v u) j
    simp only [sp2] at h1 h2
    rw [h1]; simp only [cpx]; rw [h2]

/-- Extension of the real and imaginary parts. -/
noncomputable def reE (f : (Fin 4 → ℂ) → ℂ) (z : Fin 4 → ℂ) : ℂ := (f z + sharp4 f z) / 2
noncomputable def imE (f : (Fin 4 → ℂ) → ℂ) (z : Fin 4 → ℂ) : ℂ := (f z - sharp4 f z) / (2 * Complex.I)

theorem reim_props {f : (Fin 4 → ℂ) → ℂ} {r Λ : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hb : ∀ z ∈ ball (0 : Fin 4 → ℂ) r, ‖f z‖ ≤ Λ) :
    DifferentiableOn ℂ (reE f) (ball 0 r) ∧ DifferentiableOn ℂ (imE f) (ball 0 r) ∧
    (∀ z ∈ ball (0 : Fin 4 → ℂ) r, ‖reE f z‖ ≤ Λ ∧ ‖imE f z‖ ≤ Λ) ∧
    ∀ u : Fin 4 → ℝ, reE f (cpx u) = ((f (cpx u)).re : ℂ) ∧ imE f (cpx u) = ((f (cpx u)).im : ℂ) := by
  have hs := sharp4_diff hr hf
  have d1 : DifferentiableOn ℂ (fun z => (f z + sharp4 f z) / 2) (ball 0 r) := by
    simp only [div_eq_mul_inv]; exact (hf.add hs).mul_const _
  have d2 : DifferentiableOn ℂ (fun z => (f z - sharp4 f z) / (2 * Complex.I)) (ball 0 r) := by
    simp only [div_eq_mul_inv]; exact (hf.sub hs).mul_const _
  refine ⟨d1, d2, fun z hz => ?_, fun u => ?_⟩
  · have h1 := hb z hz
    have h2 : ‖sharp4 f z‖ ≤ Λ := by unfold sharp4; rw [RCLike.norm_conj]; exact hb _ (cj_ball hr hz)
    constructor
    · unfold reE; rw [norm_div]
      have := norm_add_le (f z) (sharp4 f z)
      have e : ‖(2 : ℂ)‖ = 2 := by simp
      rw [e, div_le_iff₀ two_pos]; linarith
    · unfold imE; rw [norm_div]
      have := norm_sub_le (f z) (sharp4 f z)
      have e : ‖(2 * Complex.I : ℂ)‖ = 2 := by simp
      rw [e, div_le_iff₀ two_pos]; linarith
  · have h := sharp_real (f (cpx u))
    unfold reE imE sharp4
    rw [cj_cpx]; exact h

theorem PhiK_GG (k : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (w : ℂ) :
    PhiK k (x, y) + w = GG k ‖x - y‖ w.re w.im := by
  rw [PhiK_eq_Phi]
  unfold GG; simp only [PDE.Phi]
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
  conv_lhs => rw [hw]
  push_cast
  ring

theorem sinc_low {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (hkr : k * r ≤ 1) :
    k / (4 * Real.pi) * (1 - k * r / 4) ≤ Real.sin (k * r) / (4 * Real.pi * r) := by
  have hx : 0 < k * r := mul_pos hk hr
  have h := (Real.sin_gt_sub_cube hx).le
  have hpi := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  have e : k / (4 * Real.pi) * (1 - k * r / 4) * (4 * Real.pi * r) = k * r - (k * r) ^ 2 / 4 := by
    field_simp
  rw [e]
  nlinarith [mul_nonneg (sq_nonneg (k * r)) (by linarith : 0 ≤ 1 - k * r), sq_nonneg (k * r)]

namespace Setup
variable (S : Setup)

/-- Data for `Ω_ext`. -/
structure Ext where
  Ω : Set (EuclideanSpace ℝ (Fin 3))
  conn : IsPreconnected Ω
  dD : Disjoint Ω (closure S.D)
  dΓ : Disjoint S.Γ Ω
  bd : S.Γ ⊆ closure Ω
  unb : ∀ r : ℝ, ∃ x ∈ Ω, r < ‖x‖

variable {S} {σ : Measure S.Γ} {μ₀ : ℝ}

noncomputable def Obs.F (o : S.Obs σ μ₀) (x : S.Γ × S.Γ) : ℝ := ‖S.WΓ o.q1 x - S.WΓ o.q2 x‖

theorem sign_Γ (X : S.Ext) : ∃ c₀ > 0, ∀ (q : S.KK) (y : S.Γ), c₀ ≤ S.k / (4 * Real.pi) + (S.WΓ q (y, y)).im := by
  obtain ⟨c0, hc0, h⟩ := lem_sign_full (M := S.M) S.hk S.hDm S.hD S.hK S.hKD S.hs S.hΓ.compact S.hΓD
    X.conn X.dD X.dΓ X.bd X.unb
  exact ⟨c0, hc0, fun q y => h q q.2 y y.2⟩

theorem phase_open (X : S.Ext) (hσ : SurfDens σ) (hμ₀ : 0 < μ₀) :
    ∃ V : Set (S.Γ × S.Γ), IsOpen V ∧ V.Nonempty ∧ Good (Obs.F (S := S) (σ := σ) (μ₀ := μ₀)) Obs.δ univ V := by
  obtain ⟨p0, hp0⟩ := S.hΓ.conn.nonempty
  obtain ⟨c⟩ := S.hΓ.chart p0 hp0
  obtain ⟨h, ρ, m, B, hh, hρ, hhρ, hm, hB, hch⟩ := chord_fam c
  obtain ⟨r0, hr0, hr0c, -, Λ', hΛ', hW⟩ := S.W_pull c c hp0 hp0
  obtain ⟨c₀, hc₀, hsign⟩ := sign_Γ X
  have hk := S.hk
  have hpi := Real.pi_pos
  set Λ := Λ' + 1
  have hΛ : 0 < Λ := by positivity
  -- scales
  set h1 := min h (r0 / 2)
  have hh1 : 0 < h1 := lt_min hh (by linarith)
  set ρ1 := min ρ (r0 / 2)
  have hρ1 : 0 < ρ1 := lt_min hρ (by linarith)
  have hs1 : h1 + ρ1 ≤ r0 := by
    have := min_le_right h (r0 / 2); have := min_le_right ρ (r0 / 2); simp only [h1, ρ1]; linarith
  have hs2 : h1 + ρ1 ≤ c.r := by
    have := min_le_left h (r0 / 2); have := min_le_left ρ (r0 / 2); simp only [h1, ρ1]; linarith
  obtain ⟨a, ha, a1, a2, a3, a4⟩ : ∃ a > 0, 8 * a ≤ ρ1 ∧ S.k * (B * (2 * a)) ≤ 1 ∧
      S.k / (4 * Real.pi) * (S.k * (B * (2 * a)) / 4) ≤ c₀ / 4 ∧ 2 * Λ / ρ1 * (2 * a) ≤ c₀ / 4 := by
    set a := min (ρ1 / 8) (min (1 / (S.k * B * 2)) (min (c₀ / 4 / (S.k / (4 * Real.pi) * (S.k * (B * 2) / 4)))
      (c₀ / 4 / (2 * Λ / ρ1 * 2))))
    have l1 : a ≤ ρ1 / 8 := min_le_left _ _
    have l2 : a ≤ 1 / (S.k * B * 2) := (min_le_right _ _).trans (min_le_left _ _)
    have l3 : a ≤ c₀ / 4 / (S.k / (4 * Real.pi) * (S.k * (B * 2) / 4)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have l4 : a ≤ c₀ / 4 / (2 * Λ / ρ1 * 2) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨a, lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
      by linarith, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)] at l2; linarith
    · rw [le_div_iff₀ (by positivity)] at l3
      calc _ = a * (S.k / (4 * Real.pi) * (S.k * (B * 2) / 4)) := by ring
        _ ≤ _ := l3
    · rw [le_div_iff₀ (by positivity)] at l4
      calc _ = a * (2 * Λ / ρ1 * 2) := by ring
        _ ≤ _ := l4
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
  obtain ⟨CE, βE, hβE, hHE⟩ := lem_patch_full (S := S) hσ hμ₀ hE hEX
  obtain ⟨C, β, hβ, hline⟩ := phase_line (k := S.k) (ρ := ρ1) (a := a) (m := m) (B := B) (Λ := Λ)
    (c0 := c₀) (K := |CE|) ha (by linarith) hm hB hΛ hc₀ (abs_nonneg _)
  -- the core estimate
  have key : ∀ o : S.Obs σ μ₀, ∀ p w : Fin 2 → ℝ, ‖p‖ ≤ h1 / 2 → a ≤ ‖w‖ → ‖w‖ ≤ 2 * a →
      Obs.F o (c.phiS hp0 (p + w), c.phiS hp0 p) ≤ C * (o.δ ^ βE) ^ β := by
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
    set f : S.KK → (Fin 4 → ℂ) → ℂ := fun q z => S.W q (chi2 c c z)
    have hre := fun q => reim_props hr0 (hW q).1 (hW q).2
    have hld : ∀ {g : (Fin 4 → ℂ) → ℂ}, DifferentiableOn ℂ g (ball 0 r0) →
        DifferentiableOn ℂ (fun u => g (ln p v u)) (ball 0 ρ1) := fun hg =>
      hg.comp (ln_diff p v).differentiableOn hlnb
    -- values at real points
    have hrb : ∀ u : ℝ, |u| < ρ1 → lnR p v u ∈ ball (0 : Fin 4 → ℝ) r0 := fun u hu => by
      have h2 := hlnb u (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs])
      rw [ln_real, mem_ball_zero_iff, cpx_norm] at h2
      exact mem_ball_zero_iff.mpr h2
    set pt : ℝ → S.Γ × S.Γ := fun u => (c.phiS hp0 (p + u • v), c.phiS hp0 p)
    have hfpt : ∀ q, ∀ u : ℝ, |u| < ρ1 → f q (cpx (lnR p v u)) = S.WΓ q (pt u) := by
      intro q u hu
      simp only [f]
      rw [chi2_real c c hp0 hp0 hr0 hr0c hr0c (hrb u hu)]
      have : psi c c hp0 hp0 (lnR p v u) = pt u := by
        simp only [psi, pt]; rw [lnR_sp1, lnR_sp2]
      rw [this]; rfl
    have hmem : ∀ u : ℝ, |u| < ρ1 → p + u • v ∈ ball (0 : Fin 2 → ℝ) c.r := fun u hu => by
      rw [mem_ball_zero_iff]
      have := norm_add_le p (u • v)
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs] at this; linarith
    have hpm : p ∈ ball (0 : Fin 2 → ℝ) c.r := by rw [mem_ball_zero_iff]; linarith
    have hdist : ∀ u : ℝ, |u| < ρ1 → |u| * t u = ‖((pt u).1 : EuclideanSpace ℝ (Fin 3)) - (pt u).2‖ := by
      intro u hu
      rw [(ht u (hu.trans_le (min_le_left _ _))).2.2]
      simp only [pt]
      rw [c.phiS_val hp0 (hmem u hu), c.phiS_val hp0 hpm]
    have hGG : ∀ q, ∀ u : ℝ, |u| < ρ1 →
        GG S.k (|u| * t u) (S.WΓ q (pt u)).re (S.WΓ q (pt u)).im = S.GΓ q (pt u) := by
      intro q u hu
      rw [hdist u hu, ← PhiK_GG]; rfl
    have hwρ : ‖w‖ < ρ1 := by linarith
    have hfin := hline s (fun u => reE (f o.q1) (ln p v u)) (fun u => reE (f o.q2) (ln p v u))
      (fun u => imE (f o.q1) (ln p v u)) (fun u => imE (f o.q2) (ln p v u)) t
      (fun u => (S.WΓ o.q1 (pt u)).re) (fun u => (S.WΓ o.q2 (pt u)).re)
      (fun u => (S.WΓ o.q1 (pt u)).im) (fun u => (S.WΓ o.q2 (pt u)).im) (o.δ ^ βE)
      (Real.rpow_nonneg o.h0 _) (Real.rpow_le_one o.h0 o.h1 hβE.le)
      (hsd.mono sub1) (hld (hre o.q1).1) (hld (hre o.q2).1) (hld (hre o.q1).2.1) (hld (hre o.q2).2.1)
      (fun u hu => ?_) (fun u hu => ?_) (fun u hu1 hu2 => ?_) (fun u hu => ?_) ‖w‖ ⟨hw1, hw2⟩
    · have e1 : pt ‖w‖ = (c.phiS hp0 (p + w), c.phiS hp0 p) := by simp only [pt]; rw [hwv]
      rw [e1] at hfin
      refine le_trans (le_of_eq ?_) hfin
      show ‖S.WΓ o.q1 _ - S.WΓ o.q2 _‖ = _
      congr 1
      apply Complex.ext <;> simp
    · have h2 := hlnb u hu
      have b1 := (hre o.q1).2.2.1 _ h2
      have b2 := (hre o.q2).2.2.1 _ h2
      have hle : Λ' ≤ Λ := by simp only [Λ]; linarith
      exact ⟨hsb u (sub1 hu), b1.1.trans hle, b2.1.trans hle, b1.2.trans hle, b2.2.trans hle⟩
    · obtain ⟨t1, t2, -⟩ := ht u (hu.trans_le (min_le_left _ _))
      have r1 := (hre o.q1).2.2.2 (lnR p v u)
      have r2 := (hre o.q2).2.2.2 (lnR p v u)
      rw [← ln_real] at r1 r2
      have g1 := hfpt o.q1 u hu
      have g2 := hfpt o.q2 u hu
      rw [← ln_real] at g1 g2
      refine ⟨t1, t2, r1.1.trans ?_, r2.1.trans ?_, r1.2.trans ?_, r2.2.trans ?_⟩
      · exact congrArg (fun z : ℂ => ((z.re : ℝ) : ℂ)) g1
      · exact congrArg (fun z : ℂ => ((z.re : ℝ) : ℂ)) g2
      · exact congrArg (fun z : ℂ => ((z.im : ℝ) : ℂ)) g1
      · exact congrArg (fun z : ℂ => ((z.im : ℝ) : ℂ)) g2
    · have hu : |u| < ρ1 := by linarith
      rw [hGG o.q1 u hu, hGG o.q2 u hu]
      have hin : pt u ∈ e '' KE := by
        refine ⟨(p, u • v), ⟨mem_closedBall_zero_iff.mpr hp, mem_closedBall_zero_iff.mpr ?_, ?_⟩, rfl⟩
        · show ‖u • v‖ ≤ _
          rw [norm_smul, hv, mul_one]; exact hu2
        · show 3 * a ≤ ‖u • v‖
          rw [norm_smul, hv, mul_one]; exact hu1
      exact (hHE o _ hin).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg o.h0 _))
    · have hu0 : 0 < u := ha.trans_le hu.1
      have huρ : |u| < ρ1 := by rw [abs_of_pos hu0]; linarith [hu.2]
      obtain ⟨t1, t2, -⟩ := ht u (huρ.trans_le (min_le_left _ _))
      have hrp : 0 < u * t u := mul_pos hu0 (hm.trans_le t1)
      have hucb : (u : ℂ) ∈ ball (0 : ℂ) ρ1 := by
        rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      have hrB : u * t u ≤ B * (2 * a) := by
        have h2 := hsb u (sub1 hucb)
        rw [t2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hu0] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left hu.2 hB.le)
      have hkr : S.k * (u * t u) ≤ S.k * (B * (2 * a)) := mul_le_mul_of_nonneg_left hrB hk.le
      have hkr1 : S.k * (u * t u) ≤ 1 := hkr.trans a2
      have hsl := sinc_low hk hrp hkr1
      have hsl2 : S.k / (4 * Real.pi) - c₀ / 4 ≤ Real.sin (S.k * (u * t u)) / (4 * Real.pi * (u * t u)) := by
        refine le_trans ?_ hsl
        have h2 : S.k / (4 * Real.pi) * (S.k * (u * t u) / 4) ≤ c₀ / 4 :=
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans a3
        linarith
      have hIm : ∀ q, (S.WΓ q (pt 0)).im - c₀ / 4 ≤ (S.WΓ q (pt u)).im := by
        intro q
        have hg := hld (hre q).2.1
        have hb := dslope_bound hρ1 hg (fun z hz => ((hre q).2.2.1 _ (hlnb z hz)).2) u hucb
        have e1 := sub_smul_dslope (fun z => imE (f q) (ln p v z)) 0 (u : ℂ)
        have v1 : imE (f q) (ln p v u) = ((S.WΓ q (pt u)).im : ℂ) := by
          rw [ln_real, ((hre q).2.2.2 _).2]
          exact congrArg (fun z : ℂ => ((z.im : ℝ) : ℂ)) (hfpt q u huρ)
        have v0 : imE (f q) (ln p v 0) = ((S.WΓ q (pt 0)).im : ℂ) := by
          have h3 := ln_real p v 0
          rw [Complex.ofReal_zero] at h3
          rw [h3, ((hre q).2.2.2 _).2]
          exact congrArg (fun z : ℂ => ((z.im : ℝ) : ℂ)) (hfpt q 0 (by rw [abs_zero]; exact hρ1))
        simp only [v1, v0, sub_zero] at e1
        have h4 : |(S.WΓ q (pt u)).im - (S.WΓ q (pt 0)).im| ≤ u * (2 * Λ' / ρ1) := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← e1, norm_smul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
          exact mul_le_mul_of_nonneg_left hb hu0.le
        have h5 : u * (2 * Λ' / ρ1) ≤ 2 * Λ / ρ1 * (2 * a) := by
          rw [mul_comm]
          refine mul_le_mul ?_ hu.2 hu0.le (by positivity)
          exact div_le_div_of_nonneg_right (by simp only [Λ]; linarith) hρ1.le
        linarith [(abs_le.mp h4).1]
      have hp00 : pt 0 = (c.phiS hp0 p, c.phiS hp0 p) := by simp only [pt]; rw [zero_smul, add_zero]
      have b1 := hsign o.q1 (c.phiS hp0 p)
      have b2 := hsign o.q2 (c.phiS hp0 p)
      have i1 := hIm o.q1
      have i2 := hIm o.q2
      rw [hp00] at i1 i2
      refine ⟨cos_ge_half ?_, by linarith⟩
      rw [abs_of_pos (mul_pos hk hrp)]
      linarith [Real.pi_gt_three]
  -- the open set
  set ε := min (a / 8) (h1 / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεa : ε ≤ a / 8 := min_le_left _ _
  have hεh : ε ≤ h1 / 2 := min_le_right _ _
  set w0 : Fin 2 → ℝ := fun _ => 3 * a / 2
  have hw0 : ‖w0‖ = 3 * a / 2 := by
    simp only [w0]; rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have s1 : ball w0 ε ⊆ ball (0 : Fin 2 → ℝ) c.r := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    have := norm_add_le (x - w0) w0
    rw [sub_add_cancel, hw0] at this; linarith
  have s2 : ball (0 : Fin 2 → ℝ) ε ⊆ ball 0 c.r := ball_subset_ball (by linarith)
  refine ⟨(c.phiS hp0 '' ball w0 ε) ×ˢ (c.phiS hp0 '' ball 0 ε),
    (c.phiS_open hp0 s1 isOpen_ball).prod (c.phiS_open hp0 s2 isOpen_ball),
    ⟨(c.phiS hp0 w0, c.phiS hp0 0), ⟨w0, mem_ball_self hε, rfl⟩, ⟨0, mem_ball_self hε, rfl⟩⟩, C, βE * β, mul_pos hβE hβ, ?_⟩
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
  rw [add_sub_cancel, ← Real.rpow_mul o.h0] at hk2
  show |Obs.F o _| ≤ _
  have hnn : 0 ≤ Obs.F o (c.phiS hp0 p', c.phiS hp0 p) := norm_nonneg _
  rw [abs_of_nonneg hnn]
  exact hk2

/-- **th:phase**. -/
theorem th_phase_full (X : S.Ext) (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σ.prod σ) U) :
    ∃ C θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ q1 q2 : S.KK, ∀ x : S.Γ × S.Γ,
      ‖S.WΓ q1 x - S.WΓ q2 x‖ ≤ C * (Real.sqrt
        (∫⁻ x in U, ENNReal.ofReal ((‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖) ^ 2) ∂(σ.prod σ)).toReal) ^ θ := by
  haveI hσf : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  haveI : CompactSpace S.Γ := isCompact_iff_compactSpace.mp S.hΓ.compact
  haveI : PreconnectedSpace S.Γ := isPreconnected_iff_preconnectedSpace.mp S.hΓ.conn.isPreconnected
  set μ₀ := ((σ.prod σ) U).toReal
  have hμT : (σ.prod σ) U ≠ ⊤ := measure_ne_top _ _
  have hμ₀ : 0 < μ₀ := ENNReal.toReal_pos hUpos.ne' hμT
  have hδ : ∀ o : S.Obs σ μ₀, 0 ≤ o.δ ∧ o.δ ≤ 1 := fun o => ⟨o.h0, o.h1⟩
  -- local propagation
  have hloc : ∀ x ∈ (univ : Set (S.Γ × S.Γ)), ∃ W : Set (S.Γ × S.Γ), IsOpen W ∧ x ∈ W ∧
      ∀ V : Set (S.Γ × S.Γ), IsOpen V → V ⊆ W → V.Nonempty →
        Good (Obs.F (S := S) (σ := σ) (μ₀ := μ₀)) Obs.δ univ V →
        Good (Obs.F (S := S) (σ := σ) (μ₀ := μ₀)) Obs.δ univ W := by
    rintro ⟨x1, x2⟩ -
    obtain ⟨c1⟩ := S.hΓ.chart x1 x1.2
    obtain ⟨c2⟩ := S.hΓ.chart x2 x2.2
    obtain ⟨r, hr, r1, r2, Λ, hΛ, hW⟩ := S.W_pull c1 c2 x1.2 x2.2
    refine ⟨psi c1 c2 x1.2 x2.2 '' ball 0 (r / 2),
      psi_open c1 c2 _ _ (by linarith) (by linarith) (by linarith),
      ⟨0, mem_ball_self (by linarith), psi_zero c1 c2 _ _⟩, fun V hVo hVW hVn hV => ?_⟩
    refine box_localProp (H := Obs.F) (δ := Obs.δ) hδ hr (M := 2 * Λ + 1) (by linarith)
      (psi_cont c1 c2 x1.2 x2.2 hr r1 r2)
      (f := fun o z => S.W o.q1 (chi2 c1 c2 z) - S.W o.q2 (chi2 c1 c2 z))
      (fun o => (hW o.q1).1.sub (hW o.q2).1) (fun o z hz => ?_) (fun o u hu => ?_) hVo hVW hVn hV
    · have := norm_sub_le (S.W o.q1 (chi2 c1 c2 z)) (S.W o.q2 (chi2 c1 c2 z))
      have := (hW o.q1).2 z hz; have := (hW o.q2).2 z hz
      linarith
    · show ‖S.W o.q1 (chi2 c1 c2 (cpx u)) - S.W o.q2 (chi2 c1 c2 (cpx u))‖ = |Obs.F o _|
      rw [chi2_real c1 c2 x1.2 x2.2 hr r1 r2 hu]
      exact (abs_of_nonneg (norm_nonneg _)).symm
  obtain ⟨V, hVo, hVn, hVg⟩ := phase_open (S := S) (μ₀ := μ₀) X hσ hμ₀
  obtain ⟨C, β, hβ, hall⟩ := good_on_open hδ isPreconnected_univ hloc
    ⟨V, hVo, by rwa [univ_inter], hVg⟩ isCompact_univ le_rfl
  obtain ⟨Λ, hΛ, hWb⟩ := S.WΓ_bound
  refine ⟨max (max C 0) (2 * Λ), min β (1 / 2), lt_min hβ (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun q1 q2 x => ?_⟩
  set I := ∫⁻ x in U, ENNReal.ofReal ((‖S.GΓ q1 x‖ - ‖S.GΓ q2 x‖) ^ 2) ∂(σ.prod σ)
  have hdb : ∀ x, ‖S.WΓ q1 x - S.WΓ q2 x‖ ≤ 2 * Λ := fun x =>
    (norm_sub_le _ _).trans (by linarith [hWb q1 x, hWb q2 x])
  have hIT : I ≠ ⊤ := by
    have h1 : I ≤ ENNReal.ofReal ((2 * Λ) ^ 2) * (σ.prod σ) U := by
      rw [← setLIntegral_const]
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      have h2 := abs_norm_sub_norm_le (S.GΓ q1 x) (S.GΓ q2 x)
      have h3 : S.GΓ q1 x - S.GΓ q2 x = S.WΓ q1 x - S.WΓ q2 x := by unfold Setup.GΓ; ring
      rw [h3] at h2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h2.trans (hdb x)) 2
    exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμT.lt_top)).ne
  have hF := extend_delta (F := ‖S.WΓ q1 x - S.WΓ q2 x‖) (d := Real.sqrt I.toReal) (C := max C 0)
    (M := 2 * Λ) (β := min β (1 / 2)) (Real.sqrt_nonneg _) (lt_min hβ (by norm_num)).le (fun hd1 => ?_)
    (by rw [abs_of_nonneg (norm_nonneg _)]; exact hdb x)
  · rwa [abs_of_nonneg (norm_nonneg _)] at hF
  · set o : S.Obs σ μ₀ := 
      { q1 := q1, q2 := q2, U := U, hU := hU, hUX := hUX, hμ := (ENNReal.ofReal_toReal hμT).le
        δ := Real.sqrt I.toReal, h0 := Real.sqrt_nonneg _, h1 := hd1
        hint := by
          rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hIT] }
    have h1 := hall o trivial x trivial
    have h2 : |‖S.WΓ q1 x - S.WΓ q2 x‖| ≤ C * o.δ ^ β := by
      have e : Obs.F o x = ‖S.WΓ q1 x - S.WΓ q2 x‖ := rfl
      rw [← e]; exact h1
    exact weaken (δ := Obs.δ) hδ (lt_min hβ (by norm_num)) (min_le_left _ _) (le_max_left _ _)
      (le_max_right _ _) o h2

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.phase_open
#print axioms PaperVerify.IM8.Setup.th_phase_full
