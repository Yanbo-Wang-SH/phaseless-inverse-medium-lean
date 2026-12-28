import PaperVerify.IM8StMain
import PaperVerify.IM8Inner

/-!
# steerlem, Step 4: the adjoint estimate (assembly)

**`steer_adj`**: lem:poles (`j = 4`) gives `|T₀(z)NT₀(w)ᵗ| ≤ e^{-cp₄}`, and lem:trace gives
`‖N‖_F ≤ e^{p₂₈}e^{-cp₄}`, a contradiction.
-/

open MeasureTheory Metric Set Matrix
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8
namespace FM

/-- Scale conditions (`p₁ … p₆`, `E_j = e^{p_j}`). -/
structure Scl (K : ℝ) (n l0 : ℕ) (p1 p2 p23 p28 p4 p5 p6 : ℝ) : Prop where
  h1 : K * (1 + l0 + Real.log n) ≤ p1
  h2 : K * (1 + p1 + Real.log n) ≤ p2
  h2n : p2 ≤ n
  h23 : K * p2 * Real.log n ≤ p23
  h28 : K * p23 ≤ p28
  h4L : K * LL n l0 ≤ p4
  h4 : K * (1 + p28 + Real.log n) ≤ p4
  h5 : K * p4 ≤ p5
  h6 : K * p5 ≤ p6

theorem Scl.mono {K K' : ℝ} {n l0 : ℕ} {p1 p2 p23 p28 p4 p5 p6 : ℝ} (h : Scl K n l0 p1 p2 p23 p28 p4 p5 p6) (hK0 : 0 ≤ K') (hK : K' ≤ K) (hn : 2 ≤ n) :
    Scl K' n l0 p1 p2 p23 p28 p4 p5 p6 ∧ 0 ≤ p1 ∧ 0 ≤ p2 ∧ 0 ≤ p23 ∧ 0 ≤ p28 ∧ 0 ≤ p4 ∧ 0 ≤ p5 := by
  have hK0' : 0 ≤ K := hK0.trans hK
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hl0 : (0 : ℝ) ≤ l0 := l0.cast_nonneg
  have hLL : 0 ≤ LL n l0 := by have := (LL_facts (l0 := l0) hn).1; linarith
  have a1 : 0 ≤ p1 := le_trans (by positivity) h.h1
  have a2 : 0 ≤ p2 := le_trans (by positivity) h.h2
  have a3 : 0 ≤ p23 := le_trans (by positivity) h.h23
  have a4 : 0 ≤ p28 := le_trans (by positivity) h.h28
  have a5 : 0 ≤ p4 := le_trans (by positivity) h.h4
  have a6 : 0 ≤ p5 := le_trans (by positivity) h.h5
  refine ⟨⟨le_trans (by gcongr) h.h1, le_trans (by gcongr) h.h2, h.h2n, le_trans (by gcongr) h.h23, le_trans (by gcongr) h.h28, le_trans (by gcongr) h.h4L,
    le_trans (by gcongr) h.h4, le_trans (by gcongr) h.h5, le_trans (by gcongr) h.h6⟩, a1, a2, a3, a4, a5, a6⟩

/-- The outer potential `K - K_b = u_o + v`. -/
structure Outer (F : FM) (Φ : Prof) (s : ℝ) (N₁ N₂ : Finset E3) (p4 p6 : ℝ) (K Kb : XR F.R →L[ℂ] XR F.R) (v : E3 → ℝ) : Prop where
  mv : Measurable v
  bv : ∀ x, |v x| ≤ Real.exp (-p6)
  mul : ∀ f, ((K - Kb) f : E3 → ℂ) =ᵐ[muR F.R] fun x =>
    ((@Prof.us Φ ((by classical exact N₁ ∪ N₂ : Finset E3)) (Real.exp (-p4)) (Real.exp (-(nuP s * p4))) x + v x : ℝ) : ℂ) * (f : E3 → ℂ) x

/-- Shape of the test matrix: symmetric, zero on the `Θ×Θ` block, and zero on `𝓑ᗮ×𝓑ᗮ`. -/
structure Tst {F : FM} {n l0 : ℕ} (K Kb : XR F.R →L[ℂ] XR F.R) (N : WI n ⊕ JJ n l0 → WI n ⊕ JJ n l0 → ℝ) : Prop where
  symm : ∀ i j, N i j = N j i
  zero : ∀ i j, N (Sum.inr i) (Sum.inr j) = 0
  perp : ∀ x ∈ (ranB (l0 := l0) K Kb)ᗮ, ∀ y ∈ (ranB (l0 := l0) K Kb)ᗮ, ∑ a, ∑ b, x a * N (Sum.inl a) (Sum.inl b) * y b = 0

set_option maxHeartbeats 1000000 in
/-- A normalized `N` cannot have too small a dual norm. -/
theorem adj_aux (F : FM) (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) (Φ : Prof) {s : ℝ} (hs : 3 / 2 < s) (C₀ : ℝ) (a : ℕ) (hC₀ : 32 ≤ C₀) (ha : 4 ≤ a) :
    ∃ (Km : ℝ) (n₀ : ℕ), 1 ≤ Km ∧ 8 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (l0 : ℕ) (p1 p2 p23 p28 p4 p5 p6 : ℝ), Scl Km n l0 p1 p2 p23 p28 p4 p5 p6 →
      ∀ N₁ N₂ : Finset E3, Net F.R C₀ a n N₁ N₂ → ∀ (K Kb : XR F.R →L[ℂ] XR F.R) (v : E3 → ℝ), KB F Kb → Outer F Φ s N₁ N₂ p4 p6 K Kb v →
      F.CG * ‖K‖ ≤ 1 / 2 ∧ (∀ h : JJ n l0 → ℝ, Real.exp (-(Km * LL n l0)) * nm h ≤ nm (BB (n := n) K Kb *ᵥ h)) ∧
      ∀ N : WI n ⊕ JJ n l0 → WI n ⊕ JJ n l0 → ℝ, Tst K Kb N → fs (Matrix.of N) = 1 →
        ¬ ∀ f : shell s (shA F.R n), |∫ z, (iF f.1 z).re * dens K Kb N z| ≤ Real.exp (-p6) * ‖f‖ := by
  classical
  have hR := F.hR
  obtain ⟨δ, K₁, hδ, hK₁, HT⟩ := trace_hyp F hbR hR1
  obtain ⟨CB, hCB, HB⟩ := F.B_low
  obtain ⟨Cd, hCd, HD⟩ := dens_exp F hbR
  obtain ⟨Ca, δa, hCa, hδa, -, HA⟩ := all_bds F hbR
  obtain ⟨Cφ, hCφ, Hu⟩ := us_bd Φ
  have hν : 0 < nuP s := by unfold nuP; have : 0 < s + 3 := by linarith
                            positivity
  have hν1 : nuP s ≤ 1 / 100 := by
    unfold nuP; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = nuP s := ⟨_, rfl⟩
  rw [← hνd] at hν hν1
  obtain ⟨Cu, hCu⟩ : ∃ Cu, Cu = 2 * C₀ * Cφ + 1 := ⟨_, rfl⟩
  have hCu1 : 1 ≤ Cu := by rw [hCu]; have : 0 ≤ 2 * C₀ * Cφ := by positivity
                           linarith
  obtain ⟨C, hC⟩ : ∃ C, C = Cd * Cu ^ 2 + Ca + 32 + 2 * C₀ := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; have : 0 ≤ Cd * Cu ^ 2 := by positivity
                         linarith
  obtain ⟨D₀, c₀, c₁, a', n₁, hD₀, hc₀, hc₁, HP⟩ := poles_of_pk Φ s F.k hR hδa hC1 (56 + 2 * a)
  obtain ⟨Kp, cp, n₂, hKp, hcp, HL⟩ := lem_poles Φ (R₀ := F.R) hs F.hk.le hD₀ hc₀ hc₁ hδa a'
  obtain ⟨Kt, n₃, hKt, HTr⟩ := lem_trace hR hR1 hδ (by linarith : 1 ≤ C₀) a
  obtain ⟨Kq, hKq⟩ : ∃ Kq, Kq = 4 * ((K₁ + CB) + Real.log (2 * Cu) + a + Real.log (4 * F.CG + 1)) := ⟨_, rfl⟩
  have hCG := F.CG_nonneg
  have hl1 : 0 ≤ Real.log (2 * Cu) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log (4 * F.CG + 1) := Real.log_nonneg (by linarith)
  have hKq0 : 0 ≤ Kq := by rw [hKq]; positivity
  obtain ⟨Kr, hKr⟩ : ∃ Kr, Kr = (1 + |Real.log (F.R / 8)|) / ν := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
  obtain ⟨n₄, hn₄⟩ := exists_nat_ge (10 / δa)
  have hKK1 : 1 ≤ K₁ + CB + Kp + Kt + Kq + Kr + 2 / cp + 1 := by
    have : 0 < 2 / cp := by positivity
    linarith
  refine ⟨K₁ + CB + Kp + Kt + Kq + Kr + 2 / cp + 1, max (max n₁ n₂) (max (max n₃ n₄) 8), hKK1, (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro n hn l0 p1 p2 p23 p28 p4 p5 p6 hS N₁ N₂ HN K Kb v hKb hO
  have hn1' : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2' : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3' : n₃ ≤ n := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn
  have hn4' : n₄ ≤ n := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hn
  have hn8 : 8 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn8' : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h2c : 0 < 2 / cp := by positivity
  obtain ⟨Km, hKm⟩ : ∃ Km, Km = K₁ + CB + Kp + Kt + Kq + Kr + 2 / cp + 1 := ⟨_, rfl⟩
  rw [← hKm] at hS ⊢
  obtain ⟨-, hp1, hp2, hp23, hp28, hp4, hp5⟩ := hS.mono (K' := 0) le_rfl (by rw [hKm]; linarith) (by omega)
  have hS1 := (hS.mono (K' := K₁) (by linarith) (by rw [hKm]; linarith) (by omega)).1
  have hSB := (hS.mono (K' := CB) (by linarith) (by rw [hKm]; linarith) (by omega)).1
  have hSp := (hS.mono (K' := Kp) (by linarith) (by rw [hKm]; linarith) (by omega)).1
  have hSt := (hS.mono (K' := Kt) (by linarith) (by rw [hKm]; linarith) (by omega)).1
  have hSq := (hS.mono (K' := Kq) hKq0 (by rw [hKm]; linarith) (by omega)).1
  have hSr := (hS.mono (K' := Kr) hKr0 (by rw [hKm]; linarith) (by omega)).1
  have hSc := (hS.mono (K' := 2 / cp) h2c.le (by rw [hKm]; linarith) (by omega)).1
  have hSo := (hS.mono (K' := 1) (by linarith) (by rw [hKm]; linarith) (by omega)).1
  have hLL : 0 ≤ LL n l0 := by have := (LL_facts (l0 := l0) (show 2 ≤ n by omega)).1; linarith
  have h45 : p4 ≤ p5 := by have := hSo.h5; linarith
  have h56 : p5 ≤ p6 := by have := hSo.h6; linarith
  have h4g : ∀ X : ℝ, 0 ≤ X → X * (1 + p28 + Real.log n) ≤ p4 → X * (1 + Real.log n) ≤ p4 := fun X hX h => le_trans (by gcongr; linarith) h
  -- the outer net and bumps
  obtain ⟨𝒩, h𝒩⟩ : ∃ 𝒩 : Finset E3, 𝒩 = (by classical exact N₁ ∪ N₂ : Finset E3) := ⟨_, rfl⟩
  have hmem : ∀ w, w ∈ 𝒩 ↔ w ∈ N₁ ∨ w ∈ N₂ := fun w => by rw [h𝒩]; exact Finset.mem_union
  have hcard𝒩 : (𝒩.card : ℝ) ≤ 2 * C₀ * (n : ℝ) ^ a := by
    have h1 : 𝒩.card ≤ N₁.card + N₂.card := by rw [h𝒩]; exact Finset.card_union_le _ _
    have h2 : (𝒩.card : ℝ) ≤ N₁.card + N₂.card := by exact_mod_cast h1
    have := HN.c1; have := HN.c2; linarith
  have hO3 := hO.mul
  rw [← h𝒩, ← hνd] at hO3
  obtain ⟨x, hx⟩ : ∃ x, x = Real.exp (-((1 - 3 * ν) * p4)) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hxA : x ≤ Real.exp (-(p4 / 2)) := by
    rw [hx]; apply Real.exp_le_exp.mpr
    have : ν * p4 ≤ 1 / 100 * p4 := by gcongr
    linarith
  have hr0 := Real.exp_pos (-(ν * p4))
  have hus : ∀ w, |Φ.us 𝒩 (Real.exp (-p4)) (Real.exp (-(ν * p4))) w| ≤ Cu * (n : ℝ) ^ a * x := by
    intro w
    refine (Hu 𝒩 _ _ (Real.exp_pos _).le hr0 w).trans ?_
    have e1 : Real.exp (-p4) * ((Real.exp (-(ν * p4)) ^ 3)⁻¹ * Cφ) = Cφ * x := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, ← mul_assoc, ← Real.exp_add, hx, mul_comm]; congr 2; push_cast; ring
    rw [e1]
    calc _ ≤ 2 * C₀ * (n : ℝ) ^ a * (Cφ * x) := by gcongr
      _ = 2 * C₀ * Cφ * (n : ℝ) ^ a * x := by ring
      _ ≤ _ := by gcongr; rw [hCu]; linarith
  have hy1 : Real.exp (-p6) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨q1, q2⟩ := st_numQ (Cu := Cu) (K₁ := K₁ + CB) (A := Real.exp (-(p4 / 2))) (CG := F.CG) (K := Kq) (n := n) (l0 := l0) (a := a) (p4 := p4) (p6 := p6)
    (by omega) hCu1 (by linarith) hCG hKq.ge hSq.h4L (h4g _ hKq0 hSq.h4) (by linarith) rfl
  have hKn : ‖K - Kb‖ ≤ Cu * (n : ℝ) ^ a * Real.exp (-(p4 / 2)) + Real.exp (-p6) := by
    refine mul_norm (by positivity) hO3 fun w => (abs_add_le _ _).trans (add_le_add ((hus w).trans (by gcongr)) (hO.bv w))
  have hK : F.CG * ‖K‖ ≤ 1 / 2 := by
    have h1 : ‖K‖ ≤ ‖Kb‖ + ‖K - Kb‖ := by have := norm_add_le Kb (K - Kb); rwa [add_sub_cancel] at this
    have h2 := hKb.small
    calc _ ≤ F.CG * (‖Kb‖ + ‖K - Kb‖) := by gcongr
      _ = F.CG * ‖Kb‖ + F.CG * ‖K - Kb‖ := by ring
      _ ≤ 1 / 4 + 1 / 4 := add_le_add h2 (le_trans (by gcongr) q2)
      _ = _ := by norm_num
  have hKe : ‖K - Kb‖ ≤ Real.exp (-((K₁ + CB) * LL n l0)) := hKn.trans q1
  refine ⟨hK, fun h => ?_, fun N hN hNf hdual => ?_⟩
  · refine le_trans ?_ (HB n l0 (by omega) K Kb hKb hK (hKe.trans (Real.exp_le_exp.mpr (by
      have : 0 ≤ K₁ * LL n l0 := by positivity
      linarith))) h)
    have := nm_nonneg h
    gcongr
    rw [hKm]; linarith
  have hN1 : ∀ i j, |N i j| ≤ 1 := by
    intro i j
    have h1 : N i j ^ 2 ≤ 1 := by
      rw [← hNf, fs]
      exact (Finset.single_le_sum (f := fun j => (Matrix.of N) i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, (Matrix.of N) i j ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))
    exact (sq_le_one_iff_abs_le_one _).mp h1
  obtain ⟨T0, hT0⟩ : ∃ T0 : WI n ⊕ JJ n l0 → E3 → ℝ, T0 = fun i z => F.TT n Kb Kb z i := ⟨_, rfl⟩
  -- lem:poles
  obtain ⟨-, hbK, -⟩ : True ∧ (∀ i z, z ≠ 0 → ‖z‖ ≤ F.R → ‖F.phf n (l0 := l0) K Kb i z‖ ≤ Ca * (n : ℝ) ^ 12) ∧ True := ⟨trivial, (HA n l0 (by omega) Kb hKb).1 K hK, trivial⟩
  have HPk := (HA n l0 (by omega) Kb hKb).2.2
  rw [← hT0] at HPk
  have hpow : ∀ (Y : ℝ) (m : ℕ), Y ≤ C → m ≤ 56 + 2 * a → 0 ≤ Y → Y * (n : ℝ) ^ m ≤ C * (n : ℝ) ^ (56 + 2 * a) := fun Y m hY hm hY0 => by
    have : (n : ℝ) ^ m ≤ (n : ℝ) ^ (56 + 2 * a) := pow_le_pow_right₀ hn1 hm
    gcongr
  have hCdu : 0 ≤ Cd * Cu ^ 2 := by positivity
  have hcardι : (Fintype.card (WI n ⊕ JJ n l0) : ℝ) ≤ 32 * (n : ℝ) ^ 4 := by
    have h1 := card_WI (n := n) (by omega)
    have h2 : (Fintype.card (JJ n l0) : ℝ) ≤ Fintype.card (WI n) := by exact_mod_cast Fintype.card_subtype_le _
    rw [Fintype.card_sum]; push_cast; linarith
  have hdnpos : (0 : ℝ) < (n : ℝ) ^ (-10 : ℤ) := by positivity
  have hrR : Real.exp (-(ν * p4)) ≤ F.R / 8 / n := by
    have h1 := h4g _ hKr0 hSr.h4
    have h2 : (1 + |Real.log (F.R / 8)|) * (1 + Real.log n) ≤ ν * p4 := by
      have h3 := mul_le_mul_of_nonneg_left h1 hν.le
      have h4 : ν * (Kr * (1 + Real.log n)) = (1 + |Real.log (F.R / 8)|) * (1 + Real.log n) := by rw [hKr]; field_simp
      linarith
    have h5 : F.R / 8 / n = Real.exp (Real.log (F.R / 8) - Real.log n) := by rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log hn0]
    rw [h5]; apply Real.exp_le_exp.mpr
    have h6 := neg_abs_le (Real.log (F.R / 8))
    have h7 : 0 ≤ |Real.log (F.R / 8)| * Real.log n := by positivity
    linarith
  have hnorm𝒩 : ∀ w ∈ 𝒩, ‖w‖ = F.R * (1 - 2 / n) ∨ ‖w‖ = F.R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹) := fun w hw => by
    rcases (hmem w).mp hw with h | h
    · exact Or.inl (HN.s1 w h)
    · exact Or.inr (HN.s2 w h)
  have husz : ∀ w, w ∉ ball (0 : E3) F.R → Φ.us 𝒩 (Real.exp (-p4)) (Real.exp (-(ν * p4))) w = 0 := by
    intro w hw
    refine us_zero Φ hr0 fun w' hw' hc => hw ?_
    rw [mem_closedBall, dist_eq_norm] at hc
    rw [mem_ball_zero_iff]
    have h1 := norm_sub_norm_le w w'
    have h2 : ‖w'‖ ≤ F.R * (1 - 2 / n) := by
      rcases hnorm𝒩 w' hw' with h | h
      · exact h.le
      · rw [h]; have : 0 ≤ ((n : ℝ) ^ 5)⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) F.hR.le
    have h3 : F.R * (1 - 2 / (n : ℝ)) + F.R / 8 / n < F.R := by
      have : 0 < F.R / n := by positivity
      have e : F.R * (1 - 2 / (n : ℝ)) + F.R / 8 / n = F.R - 15 / 8 * (F.R / n) := by ring
      rw [e]; linarith
    linarith
  have hexp : ∀ z ∈ Sc F.R, |dens K Kb N z - (D00 N T0 z + ∫ x, Φ.us 𝒩 (Real.exp (-p4)) (Real.exp (-(nuP s * p4))) x * (kk F.k z x * PPs N T0 z x + HH N T0 (F.phf n Kb Kb) (F.rh n Kb) z x))| ≤
      C * (n : ℝ) ^ (56 + 2 * a) * (Real.exp (-((2 - 6 * nuP s) * p4)) + Real.exp (-p6)) := by
    intro z hz
    have h1 := HD n l0 hn8 K Kb hKb hK _ v Cu x (Real.exp (-p6)) a (us_meas Φ 𝒩 _ _) hO.mv hCu1 hx0 (Real.exp_pos _).le hy1 hus hO.bv hO3 N hN.symm hN1 z hz
    rw [← hT0] at h1
    rw [← hνd]
    have e1 : ∫ w, Φ.us 𝒩 (Real.exp (-p4)) (Real.exp (-(ν * p4))) w * (kk F.k z w * PPs N T0 z w + HH N T0 (F.phf n Kb Kb) (F.rh n Kb) z w) ∂(muR F.R) =
        ∫ w, Φ.us 𝒩 (Real.exp (-p4)) (Real.exp (-(ν * p4))) w * (kk F.k z w * PPs N T0 z w + HH N T0 (F.phf n Kb Kb) (F.rh n Kb) z w) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [husz w hw, zero_mul]
    rw [e1] at h1
    have e2 : x ^ 2 = Real.exp (-((2 - 6 * ν) * p4)) := by rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e2] at h1
    refine h1.trans ?_
    have := hpow (Cd * Cu ^ 2) (56 + 2 * a) (by rw [hC]; linarith) le_rfl hCdu
    gcongr
  obtain ⟨Pt, HPt, hPt⟩ := HP n hn1' _ N T0 (F.phf n Kb Kb) (F.rh n Kb) (Ca * (n : ℝ) ^ 12) HPk
    (one_le_mul_of_one_le_of_one_le hCa (one_le_pow₀ hn1)) (hpow Ca 12 (by rw [hC]; linarith) (by omega) (by linarith))
    (hcardι.trans (hpow 32 4 (by rw [hC]; linarith) (by omega) (by norm_num))) hN1 𝒩 (hcard𝒩.trans (hpow (2 * C₀) a (by rw [hC]; linarith) (by omega) (by linarith)))
    hnorm𝒩 (by
      intro w hw w' hw' hne hnn
      have hne12 : F.R * (1 - 2 / (n : ℝ)) ≠ F.R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹) := by
        intro h
        have : 0 < F.R * ((n : ℝ) ^ 5)⁻¹ := by positivity
        linarith
      rcases (hmem w).mp hw with h | h <;> rcases (hmem w').mp hw' with h' | h'
      · exact HN.sep1 w h w' h' hne
      · exact absurd (by rw [← HN.s1 w h, ← HN.s2 w' h', hnn]) hne12
      · exact absurd (by rw [← HN.s2 w h, ← HN.s1 w' h', hnn]) hne12
      · exact HN.sep2 w h w' h' hne)
    p4 p6 (dens K Kb N) (dens_meas K Kb N) (by
      refine ⟨(32 * (n : ℝ) ^ 4) ^ 2 * (Ca * (n : ℝ) ^ 12) ^ 2, fun z => ?_⟩
      have hM0 : 0 ≤ Ca * (n : ℝ) ^ 12 := by positivity
      rw [dens]
      split_ifs with hz
      · have hz0 : z ≠ 0 := fun h => by have := hz.1; rw [h, norm_zero] at this; linarith
        have hb : ∀ i, |F.TT n (l0 := l0) K Kb z i| ≤ Ca * (n : ℝ) ^ 12 := fun i => by
          rw [TT_phf]; exact (Complex.abs_re_le_norm _).trans (hbK i z hz0 hz.2)
        calc _ ≤ ∑ _i : WI n ⊕ JJ n l0, ∑ _j : WI n ⊕ JJ n l0, (Ca * (n : ℝ) ^ 12) * 1 * (Ca * (n : ℝ) ^ 12) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_mul]; have := hb i; have := hb j; have := hN1 i j; gcongr))
          _ = (Fintype.card (WI n ⊕ JJ n l0) : ℝ) * (Fintype.card (WI n ⊕ JJ n l0) : ℝ) * (Ca * (n : ℝ) ^ 12) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
          _ ≤ (32 * (n : ℝ) ^ 4) * (32 * (n : ℝ) ^ 4) * (Ca * (n : ℝ) ^ 12) ^ 2 := by gcongr
          _ = _ := by ring
      · rw [abs_zero]; positivity) hexp hdual
  have hpol := HL n hn2' 0 p4 p5 p6 le_rfl (by rw [add_zero]; exact h4g _ hKp.le hSp.h4) hSp.h5 hSp.h6 _ _ _ _ _ _ _ _ _ _ HPt
  -- lem:trace
  obtain ⟨f, g, Q, hfg, hQ1, hQ2, hQO, hQJ, hQP⟩ := rot (J := JJ n l0) (ranB (l0 := l0) K Kb)
  have hK₁e : ‖K - Kb‖ ≤ Real.exp (-(K₁ * LL n l0)) := hKe.trans (Real.exp_le_exp.mpr (by
      have : 0 ≤ CB * LL n l0 := by positivity
      linarith))
  obtain ⟨Fc, HTH⟩ := HT C₀ a hC₀ ha n l0 hn8 K Kb hKb hK hK₁e p1 hS1.h1 N₁ N₂ HN f g Q hfg hQ1 hQO hQJ
  have hNt : (Matrix.of N)ᵀ = Matrix.of N := by ext i j; exact hN.symm j i
  have hfin := HTr n hn3' (Fin f ⊕ JJ n l0) (Fin g) p1 p2 p23 p28 hp1 hSt.h2 hSt.h2n hSt.h23 hSt.h28 _ _ N₁ N₂ _ Fc HTH (Qᵀ * Matrix.of N * Q)
    (by rw [transpose_mul, transpose_mul, transpose_transpose, hNt, Matrix.mul_assoc]) (by
      intro i j
      obtain ⟨o, ho, -, ho1, ho2⟩ := hQP i
      obtain ⟨o', ho', -, ho1', ho2'⟩ := hQP j
      rw [← hN.perp o ho o' ho']
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [ho2', mul_zero, Finset.sum_const_zero, add_zero, ho1', Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, ho1, ho2, zero_mul]
      simp only [Finset.sum_mul]
      exact Finset.sum_comm) (Real.exp (-(cp * p4))) (Real.exp_pos _).le (by
      intro w hw z hz hzw
      have hw𝒩 : w ∈ 𝒩 := (hmem w).mpr hw
      have hzS : z ∈ Sc F.R := by
        have h0 : z ∈ closedBall z (0 : ℝ) := mem_closedBall_self le_rfl
        exact sc_ball hR hn8 hz (by positivity) h0
      -- directions
      obtain ⟨e, he, t, ht, hzt⟩ : ∃ e : E3, ‖e‖ = 1 ∧ ∃ t : ℝ, |t| = dist z w ∧ z = w + t • e := by
        by_cases hzw0 : z = w
        · obtain ⟨u, hu, -⟩ := exists_perp 0 0
          exact ⟨u, hu, 0, by rw [hzw0]; simp, by rw [hzw0]; simp⟩
        · have hr : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw0)
          refine ⟨‖z - w‖⁻¹ • (z - w), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'], ‖z - w‖, by rw [abs_of_pos hr, dist_eq_norm], ?_⟩
          erw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
      have h1 := hpol w hw𝒩 e he t (by rw [ht]; exact hzw)
      have hδt : |t| < δa := by
        rw [ht]; refine hzw.trans_lt ?_
        have h2 : 10 / δa ≤ (n : ℝ) := hn₄.trans (by exact_mod_cast hn4')
        rw [div_le_iff₀ hδa] at h2
        have h3 : (n : ℝ) ^ (-3 : ℤ) * (n * n * n) = 1 := by
          rw [_root_.zpow_neg, zpow_ofNat, show (n : ℝ) * n * n = (n : ℝ) ^ 3 by ring]
          exact inv_mul_cancel₀ (by positivity)
        have h4 : (0 : ℝ) < (n : ℝ) ^ (-3 : ℤ) := by positivity
        have h5 : (n : ℝ) ^ (-3 : ℤ) * n < 1 := by
          have : (1 : ℝ) < n * n := by nlinarith
          calc (n : ℝ) ^ (-3 : ℤ) * n = (n : ℝ) ^ (-3 : ℤ) * n * 1 := (mul_one _).symm
            _ < (n : ℝ) ^ (-3 : ℤ) * n * (n * n) := by gcongr
            _ = 1 := by rw [← h3]; ring
        calc 10 * (n : ℝ) ^ (-3 : ℤ) ≤ (n * δa) * (n : ℝ) ^ (-3 : ℤ) := by gcongr
          _ = δa * ((n : ℝ) ^ (-3 : ℤ) * n) := by ring
          _ < δa * 1 := by gcongr
          _ = δa := mul_one _
      rw [hPt w hw𝒩 e he t hδt (by rw [← hzt]; exact hzS), ← hzt, Complex.norm_real, Real.norm_eq_abs] at h1
      have e1 : (Qᵀ *ᵥ F.TT n Kb Kb z) ⬝ᵥ ((Qᵀ * Matrix.of N * Q) *ᵥ (Qᵀ *ᵥ F.TT n Kb Kb w)) = F.TT n Kb Kb z ⬝ᵥ (Matrix.of N *ᵥ F.TT n Kb Kb w) := by
        rw [mulVec_mulVec, Matrix.mul_assoc (Qᵀ * Matrix.of N), hQ2, Matrix.mul_one, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
          mulVec_mulVec, hQ2, one_mulVec]
      have e2 : PPs N T0 z w = 2 * (F.TT n Kb Kb z ⬝ᵥ (Matrix.of N *ᵥ F.TT n Kb Kb w)) := by
        rw [PPs, dotProduct]; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulVec, dotProduct, Finset.mul_sum, hT0]
        exact Finset.sum_congr rfl fun j _ => by rw [Matrix.of_apply]; ring
      rw [e1]
      rw [e2, abs_mul, abs_two] at h1
      have := abs_nonneg (F.TT n Kb Kb z ⬝ᵥ (Matrix.of N *ᵥ F.TT n Kb Kb w))
      linarith)
  have hfs : 1 ≤ fs (Qᵀ * Matrix.of N * Q) := by
    have h1 := hs_lower Qᵀ (κ := 1) zero_le_one (fun x => by
      rw [one_mul, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hQ2, one_mulVec]) (Matrix.of N)
    rw [transpose_transpose, hNf] at h1; linarith
  have h1 : (1 : ℝ) ≤ Real.sqrt (fs (Qᵀ * Matrix.of N * Q)) := Real.one_le_sqrt.mpr hfs
  have h2 := h1.trans hfin
  rw [← Real.exp_add] at h2
  have h3 : p28 + -(cp * p4) < 0 := by
    have h4 : cp * (2 / cp * (1 + p28 + Real.log n)) ≤ cp * p4 := by have := hSc.h4; gcongr
    have h5 : cp * (2 / cp * (1 + p28 + Real.log n)) = 2 * (1 + p28 + Real.log n) := by field_simp
    linarith
  have := Real.exp_lt_one_iff.mpr h3
  linarith

/-- **Adjoint estimate**. -/
theorem steer_adj (F : FM) (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) (Φ : Prof) {s : ℝ} (hs : 3 / 2 < s) (C₀ : ℝ) (a : ℕ) (hC₀ : 32 ≤ C₀) (ha : 4 ≤ a) :
    ∃ (Km : ℝ) (n₀ : ℕ), 1 ≤ Km ∧ 8 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ (l0 : ℕ) (p1 p2 p23 p28 p4 p5 p6 : ℝ), Scl Km n l0 p1 p2 p23 p28 p4 p5 p6 →
      ∀ N₁ N₂ : Finset E3, Net F.R C₀ a n N₁ N₂ → ∀ (K Kb : XR F.R →L[ℂ] XR F.R) (v : E3 → ℝ), KB F Kb → Outer F Φ s N₁ N₂ p4 p6 K Kb v →
      F.CG * ‖K‖ ≤ 1 / 2 ∧ (∀ h : JJ n l0 → ℝ, Real.exp (-(Km * LL n l0)) * nm h ≤ nm (BB (n := n) K Kb *ᵥ h)) ∧
      ∀ N : WI n ⊕ JJ n l0 → WI n ⊕ JJ n l0 → ℝ, Tst K Kb N → ∀ c : ℝ, 0 ≤ c →
        (∀ f : shell s (shA F.R n), |∫ z, (iF f.1 z).re * dens K Kb N z| ≤ c * ‖f‖) → Real.exp (-p6) * Real.sqrt (fs (Matrix.of N)) ≤ c := by
  obtain ⟨Km, n₀, h1, h2, H⟩ := adj_aux F hbR hR1 Φ hs C₀ a hC₀ ha
  refine ⟨Km, n₀, h1, h2, fun n hn l0 p1 p2 p23 p28 p4 p5 p6 hS N₁ N₂ HN K Kb v hKb hO => ?_⟩
  obtain ⟨a1, a2, a3⟩ := H n hn l0 p1 p2 p23 p28 p4 p5 p6 hS N₁ N₂ HN K Kb v hKb hO
  refine ⟨a1, a2, fun N hN c hc0 hc => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hfs0 : 0 ≤ fs (Matrix.of N) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.sqrt (fs (Matrix.of N)) := ⟨_, rfl⟩
  rw [← hθ] at hlt
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact Real.sqrt_nonneg _
  have hθ2 : θ ^ 2 = fs (Matrix.of N) := by rw [hθ]; exact Real.sq_sqrt hfs0
  rcases hθ0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero] at hlt; linarith
  · refine a3 (fun i j => θ⁻¹ * N i j) ⟨fun i j => by rw [hN.symm], fun i j => by rw [hN.zero, mul_zero], fun x hx y hy => ?_⟩ ?_ fun f => ?_
    · have := hN.perp x hx y hy
      have e : ∑ a, ∑ b, x a * (θ⁻¹ * N (Sum.inl a) (Sum.inl b)) * y b = θ⁻¹ * ∑ a, ∑ b, x a * N (Sum.inl a) (Sum.inl b) * y b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [e, this, mul_zero]
    · have e : fs (Matrix.of fun i j => θ⁻¹ * N i j) = (θ⁻¹) ^ 2 * fs (Matrix.of N) := by
        simp only [fs, Matrix.of_apply, mul_pow, Finset.mul_sum]
      rw [e, ← hθ2]; field_simp
    · have e : ∀ z, dens K Kb (fun i j => θ⁻¹ * N i j) z = θ⁻¹ * dens K Kb N z := by
        intro z; simp only [dens]
        split_ifs
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        · rw [mul_zero]
      have e2 : ∫ z, (iF f.1 z).re * dens K Kb (fun i j => θ⁻¹ * N i j) z = θ⁻¹ * ∫ z, (iF f.1 z).re * dens K Kb N z := by
        rw [← integral_const_mul]; congr 1; funext z; rw [e]; ring
      rw [e2, abs_mul, abs_of_pos (inv_pos.mpr h0)]
      have h5 := hc f
      calc θ⁻¹ * |∫ z, (iF f.1 z).re * dens K Kb N z| ≤ θ⁻¹ * (c * ‖f‖) := by gcongr
        _ ≤ θ⁻¹ * (Real.exp (-p6) * θ * ‖f‖) := by gcongr
        _ = _ := by field_simp

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.steer_adj
