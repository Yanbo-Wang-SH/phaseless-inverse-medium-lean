import PaperVerify.IM8CoAz
import PaperVerify.IM8DcP

/-!
# Fields on the core are approximately of low azimuthal order

`T = U - VK_cU = h_a + V((K-K_c)U)`, `K - K_c = W + A`, where the output of `W` lives in `|x| ≥ R/2` and the
output of `A` in `H = span h_c`.
**`T_tail`**: there is `t ∈ Az J m` such that the pairing of `T - t` with any `ψ` supported in the core is
`≤ C(n+1)^4 2^{-m}‖ψ‖`.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8
namespace FM

/-- Smallness on the core. -/
def CSm (F : FM) (ε : ℝ) (f : XR F.R) : Prop := ∀ ψ : XR F.R, SupB F.b F.R ψ → ‖pair (muR F.R) ψ f‖ ≤ ε * ‖ψ‖

variable {F : FM} {n : ℕ}

theorem CSm.add {ε δ : ℝ} {f g : XR F.R} (hf : CSm F ε f) (hg : CSm F δ g) : CSm F (ε + δ) (f + g) := fun ψ h => by
  rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (hf ψ h) (hg ψ h))

theorem CSm.mono {ε δ : ℝ} {f : XR F.R} (hf : CSm F ε f) (h : ε ≤ δ) : CSm F δ f := fun ψ hψ => (hf ψ hψ).trans (by gcongr)

theorem CSm.zero {ε : ℝ} (h : 0 ≤ ε) : CSm F ε 0 := fun ψ _ => by rw [map_zero, norm_zero]; positivity

theorem CSm.of_norm (f : XR F.R) : CSm F ‖f‖ f := fun ψ _ => by rw [mul_comm]; exact pair_le _ _ _

theorem CSm.smul {ε : ℝ} {f : XR F.R} (hf : CSm F ε f) (c : ℂ) : CSm F (‖c‖ * ε) (c • f) := fun ψ h => by
  rw [map_smul, smul_eq_mul, norm_mul, mul_assoc]; gcongr; exact hf ψ h

theorem CSm.sum {ι : Type*} (s : Finset ι) {ε : ℝ} {f : ι → XR F.R} (hf : ∀ i, CSm F ε (f i)) : CSm F (s.card * ε) (∑ i ∈ s, f i) := fun ψ h => by
  rw [map_sum]
  refine (norm_sum_le_of_le _ fun i _ => hf i ψ h).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Field of an exterior source. -/
theorem out_split (F : FM) (hbR : F.b ≤ F.R / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (J m : ℕ) (g : XR F.R), OutS g →
    ∃ t ∈ Az (rotZ (Real.pi / J)) F.R J m, CSm F (C * (1 / 4) ^ m * ‖g‖) (Vre F.k F.R g - t) := by
  classical
  obtain ⟨C, hC, H⟩ := F.tail_ann hbR
  refine ⟨C * 2, by positivity, fun J m g hg => ?_⟩
  refine ⟨∑ c : WI m, pair (muR F.R) (F.hb' m c) (Vre F.k F.R g) • F.hb' m c, ?_, fun ψ hψ => ?_⟩
  · refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    exact az_wave F.hbR c (by have := c.1.2; omega)
  · obtain ⟨φ, hφ⟩ : ∃ φ, φ = ψ - ∑ c : WI m, pair (muR F.R) (F.hb' m c) ψ • F.hb' m c := ⟨_, rfl⟩
    have h1 : pair (muR F.R) ψ (Vre F.k F.R g - ∑ c : WI m, pair (muR F.R) (F.hb' m c) (Vre F.k F.R g) • F.hb' m c) = pair (muR F.R) φ (Vre F.k F.R g) := by
      rw [hφ, map_sub, map_sub, ContinuousLinearMap.sub_apply, map_sum, map_sum, ContinuousLinearMap.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, pair_symm _ ψ (F.hb' m c), mul_comm]
    have h2 : SupB F.b F.R φ := by rw [hφ]; exact hψ.sub (SupB.sum _ fun c => (hv_supB _ _ _ _).smul _)
    have h3 : ∀ a : WI m, pair (muR F.R) (F.hb' m a) φ = 0 := fun a => by
      rw [hφ, map_sub, map_sum]
      simp_rw [map_smul, hb_pair, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp
    have h4 : ‖∑ c : WI m, pair (muR F.R) (F.hb' m c) ψ • F.hb' m c‖ ≤ ‖ψ‖ := by
      have e1 := (F.hb_on m).inner_sum (fun c => pair (muR F.R) (F.hb' m c) ψ) (fun c => pair (muR F.R) (F.hb' m c) ψ) Finset.univ
      have e2 : ‖∑ c : WI m, pair (muR F.R) (F.hb' m c) ψ • F.hb' m c‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
        refine le_trans (le_of_eq ?_) (hb_bessel (F := F) (n := m) ψ)
        rw [@norm_sq_eq_re_inner ℂ, e1, map_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        exact Complex.ofReal_re _
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e2
    have h5 : ‖φ‖ ≤ 2 * ‖ψ‖ := by rw [hφ]; refine (norm_sub_le _ _).trans ?_; linarith
    rw [h1]
    refine (H m φ h2 h3 g hg).trans ?_
    calc _ ≤ C * (1 / 4) ^ m * (2 * ‖ψ‖) * ‖g‖ := by gcongr
      _ = _ := by ring

/-- The part of `h_c` in `|x| < R/2`. -/
theorem h_split (F : FM) (c : WI n) : ∃ p g : XR F.R, F.h n c = p + g ∧ ‖p‖ ≤ 2 * (1 / 2) ^ (c.1 : ℕ) ∧ OutS g ∧ ‖g‖ ≤ 3 := by
  have hR := F.hR
  have hk := F.hk
  have hR2 : 0 < F.R / 2 := by positivity
  have hkR2 : F.k * (F.R / 2) ≤ 1 / 2 := le_trans (by nlinarith) F.hkR
  have a1 := alSq_pos (c.1 : ℕ) hk hR F.hkR
  have a2 := alSq_pos (c.1 : ℕ) hk hR2 hkR2
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Real.sqrt (alSq c.1 F.k F.R))⁻¹ * Real.sqrt (alSq c.1 F.k (F.R / 2)) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrb : r ≤ 2 * (1 / 2) ^ (c.1 : ℕ) := by
    have h3 := al_ratio (c.1 : ℕ) hk hR2 (by linarith : F.R / 2 ≤ F.R) F.hkR
    have e1 : F.R / 2 / F.R = 1 / 2 := by field_simp
    rw [e1] at h3
    have h2 : 0 < Real.sqrt (alSq c.1 F.k F.R) := Real.sqrt_pos.mpr a1
    rw [hr, inv_mul_le_iff₀ h2]
    have h4 : alSq c.1 F.k (F.R / 2) ≤ (Real.sqrt (alSq c.1 F.k F.R) * (2 * (1 / 2) ^ (c.1 : ℕ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt a1.le]
      refine h3.trans ?_
      have e2 : (1 / 2 : ℝ) ^ (2 * (c.1 : ℕ) + 3) = 1 / 8 * ((1 / 2) ^ (c.1 : ℕ)) ^ 2 := by rw [pow_add, pow_mul, ← pow_mul, ← pow_mul, mul_comm 2]; norm_num; ring
      rw [e2]
      have : 0 ≤ ((1 / 2 : ℝ) ^ (c.1 : ℕ)) ^ 2 * alSq c.1 F.k F.R := by positivity
      nlinarith
    calc _ ≤ Real.sqrt ((Real.sqrt (alSq c.1 F.k F.R) * (2 * (1 / 2) ^ (c.1 : ℕ))) ^ 2) := Real.sqrt_le_sqrt h4
      _ = _ := Real.sqrt_sq (by positivity)
  obtain ⟨w, hw⟩ : ∃ w : XR F.R, w = hv F.k (F.R / 2) F.R c := ⟨_, rfl⟩
  have hwn : ‖w‖ = 1 := by rw [hw]; exact (hv_orthonormal hk hR2 (by linarith : F.R / 2 ≤ F.R) hkR2).1 c
  have hhn : ‖F.h n c‖ = 1 := (F.h_on n).1 c
  refine ⟨(r : ℂ) • w, F.h n c - (r : ℂ) • w, by abel, ?_, ?_, ?_⟩
  · rw [norm_smul, hwn, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hrb
  · filter_upwards [Lp.coeFn_sub (F.h n c) ((r : ℂ) • w), Lp.coeFn_smul (r : ℂ) w, F.h_ae n c, hv_ae F.k (F.R / 2) F.R c] with x b1 b2 b3 b4 hx
    have hx1 : x ∈ ball (0 : E3) (F.R / 2) := by rwa [mem_ball_zero_iff]
    have hx2 : x ∈ ball (0 : E3) F.R := by rw [mem_ball_zero_iff]; linarith
    have hne : Real.sqrt (alSq c.1 F.k (F.R / 2)) ≠ 0 := (Real.sqrt_pos.mpr a2).ne'
    have c1 : (F.h n c : E3 → ℂ) x = ((Real.sqrt (alSq c.1 F.k F.R))⁻¹ * wav F.k c.1 (ph c.1 c.2) x : ℝ) := by rw [b3]; rfl
    have c2 : (w : E3 → ℂ) x = ((Real.sqrt (alSq c.1 F.k (F.R / 2)))⁻¹ * wav F.k c.1 (ph c.1 c.2) x : ℝ) := by
      rw [hw, b4, hfun, indicator_of_mem hx1]
    rw [b1, Pi.sub_apply, b2, Pi.smul_apply, smul_eq_mul, c1, c2, ← Complex.ofReal_mul, ← Complex.ofReal_sub, hr]
    have : (Real.sqrt (alSq c.1 F.k F.R))⁻¹ * wav F.k c.1 (ph c.1 c.2) x - (Real.sqrt (alSq c.1 F.k F.R))⁻¹ * Real.sqrt (alSq c.1 F.k (F.R / 2)) *
        ((Real.sqrt (alSq c.1 F.k (F.R / 2)))⁻¹ * wav F.k c.1 (ph c.1 c.2) x) = 0 := by field_simp; ring
    rw [this, Complex.ofReal_zero]
  · refine (norm_sub_le _ _).trans ?_
    rw [hhn, norm_smul, hwn, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0]
    have : (1 / 2 : ℝ) ^ (c.1 : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

/-- A single `V h_c`. -/
theorem Vh_split (F : FM) (hbR : F.b ≤ F.R / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n J m : ℕ) (c : WI n),
    ∃ t ∈ Az (rotZ (Real.pi / J)) F.R J m, CSm F (C * (1 / 2) ^ m) (Vre F.k F.R (F.h n c) - t) := by
  obtain ⟨C, hC, H⟩ := out_split F hbR
  refine ⟨F.CG * 2 + C * 3, by have := F.CG_nonneg; positivity, fun n J m c => ?_⟩
  have hCG := F.CG_nonneg
  by_cases hc : (c.1 : ℕ) ≤ m
  · refine ⟨Vre F.k F.R (F.h n c), Az_V _ (az_wave le_rfl c hc), ?_⟩
    rw [sub_self]; exact CSm.zero (by positivity)
  · push_neg at hc
    obtain ⟨p, g, e, hp, hg, hgn⟩ := F.h_split c
    obtain ⟨t, ht, h1⟩ := H J m g hg
    refine ⟨t, ht, ?_⟩
    have e2 : Vre F.k F.R (F.h n c) - t = Vre F.k F.R p + (Vre F.k F.R g - t) := by rw [e, map_add]; abel
    rw [e2]
    refine ((CSm.of_norm _).add h1).mono ?_
    have h2 : ‖Vre F.k F.R p‖ ≤ F.CG * (2 * (1 / 2) ^ m) := by
      refine ((Vre F.k F.R).le_opNorm p).trans (mul_le_mul F.V_le_CG (hp.trans ?_) (norm_nonneg _) hCG)
      have : (1 / 2 : ℝ) ^ (c.1 : ℕ) ≤ (1 / 2) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc.le
      linarith
    have h3 : C * (1 / 4) ^ m * ‖g‖ ≤ C * (1 / 2) ^ m * 3 := by gcongr; norm_num
    linarith

/-- **The field on the core**. -/
theorem T_tail (F : FM) (hbR : F.b ≤ F.R / 100) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n J m : ℕ) (K Kc W A : XR F.R →L[ℂ] XR F.R), F.CG * ‖K‖ ≤ 1 / 2 → F.CG * ‖Kc‖ ≤ 1 / 2 →
    K = Kc + W + A → OutK W → (∀ f, ∃ η : WI n → ℂ, (∀ c, ‖η c‖ ≤ ‖f‖) ∧ A f = ∑ c, η c • F.h n c) → ‖A‖ ≤ 1 → ∀ a : WI n,
      ∃ t ∈ Az (rotZ (Real.pi / J)) F.R J m, CSm F (C * ((n : ℝ) + 1) ^ 4 * (1 / 2) ^ m) (F.Uc n K a - Vre F.k F.R (Kc (F.Uc n K a)) - t) := by
  classical
  obtain ⟨C1, hC1, H1⟩ := out_split F hbR
  obtain ⟨C2, hC2, H2⟩ := Vh_split F hbR
  have hCG := F.CG_pos
  refine ⟨3 + C1 * (2 * (F.CG⁻¹ + 1)) + 2 * C2, by positivity, fun n J m K Kc W A hK hKc hKe hW hA hAn a => ?_⟩
  obtain ⟨U, hU⟩ : ∃ U, U = F.Uc n K a := ⟨_, rfl⟩
  have hUn : ‖U‖ ≤ 2 := by rw [hU]; exact Uc_norm hK a
  have e0 : U = F.h n a + Vre F.k F.R (K U) := by rw [hU]; exact Uc_eq hK a
  rw [← hU]
  have e1 : U - Vre F.k F.R (Kc U) = F.h n a + Vre F.k F.R (W U) + Vre F.k F.R (A U) := by
    have : K U = Kc U + W U + A U := by rw [hKe]; rfl
    conv_lhs => lhs; rw [e0]
    rw [this, map_add, map_add]; abel
  have hWn : ‖W‖ ≤ F.CG⁻¹ + 1 := by
    have h1 : W = K - Kc - A := by rw [hKe]; abel
    have h2 : ∀ L : XR F.R →L[ℂ] XR F.R, F.CG * ‖L‖ ≤ 1 / 2 → ‖L‖ ≤ F.CG⁻¹ * (1 / 2) := fun L hL => by rwa [← div_eq_inv_mul, le_div_iff₀ hCG, mul_comm]
    rw [h1]; refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le K Kc; have := h2 K hK; have := h2 Kc hKc; linarith
  have q1 : (1 / 4 : ℝ) ^ m ≤ (1 / 2) ^ m := by gcongr; norm_num
  have q0 : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  -- the three terms
  obtain ⟨t0, ht0, g0⟩ : ∃ t ∈ Az (rotZ (Real.pi / J)) F.R J m, CSm F (3 * (1 / 2) ^ m) (F.h n a - t) := by
    by_cases ha : (a.1 : ℕ) ≤ m
    · refine ⟨F.h n a, az_wave le_rfl a ha, ?_⟩
      rw [sub_self]; exact CSm.zero (by positivity)
    · push_neg at ha
      refine ⟨0, Submodule.zero_mem _, fun ψ hψ => ?_⟩
      rw [sub_zero, h_supB hψ a, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖pair (muR F.R) (F.hb' n a) ψ‖ ≤ ‖ψ‖ := by
        have := pair_le F.R (F.hb' n a) ψ
        rwa [(F.hb_on n).1 a, one_mul] at this
      have h2 : (1 / 4 : ℝ) ^ (a.1 : ℕ) ≤ (1 / 4) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha.le
      have h3 := F.al_small hbR a.1
      exact mul_le_mul (h3.trans (by linarith)) h1 (norm_nonneg _) (by positivity)
  obtain ⟨t1, ht1, g1⟩ := H1 J m (W U) (hW U)
  obtain ⟨η, hη, hAe⟩ := hA U
  choose t2 ht2 g2 using fun c : WI n => H2 n J m c
  refine ⟨t0 + t1 + ∑ c, η c • t2 c, Submodule.add_mem _ (Submodule.add_mem _ ht0 ht1) (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (ht2 c)), ?_⟩
  have e2 : U - Vre F.k F.R (Kc U) - (t0 + t1 + ∑ c, η c • t2 c) = (F.h n a - t0) + (Vre F.k F.R (W U) - t1) + ∑ c, η c • (Vre F.k F.R (F.h n c) - t2 c) := by
    rw [e1, hAe, map_sum]
    simp_rw [map_smul, smul_sub]
    rw [Finset.sum_sub_distrib]; abel
  rw [e2]
  have g3 : CSm F ((Finset.univ : Finset (WI n)).card * (2 * (C2 * (1 / 2) ^ m))) (∑ c, η c • (Vre F.k F.R (F.h n c) - t2 c)) :=
    CSm.sum _ fun c => ((g2 c).smul (η c)).mono (by gcongr; exact (hη c).trans hUn)
  refine ((g0.add g1).add g3).mono ?_
  have hc : ((Finset.univ : Finset (WI n)).card : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by rw [Finset.card_univ]; exact card_WI'
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by have := n.cast_nonneg (α := ℝ); linarith)
  have h2 : ‖W U‖ ≤ 2 * (F.CG⁻¹ + 1) := by
    refine (W.le_opNorm U).trans ?_
    calc _ ≤ (F.CG⁻¹ + 1) * 2 := mul_le_mul hWn hUn (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc _ ≤ 3 * (1 / 2) ^ m + C1 * (1 / 2) ^ m * (2 * (F.CG⁻¹ + 1)) + ((n : ℝ) + 1) ^ 4 * (2 * (C2 * (1 / 2) ^ m)) := by gcongr
    _ = (3 + C1 * (2 * (F.CG⁻¹ + 1))) * (1 / 2) ^ m * 1 + 2 * C2 * ((n : ℝ) + 1) ^ 4 * (1 / 2) ^ m := by ring
    _ ≤ (3 + C1 * (2 * (F.CG⁻¹ + 1))) * (1 / 2) ^ m * ((n : ℝ) + 1) ^ 4 + 2 * C2 * ((n : ℝ) + 1) ^ 4 * (1 / 2) ^ m := by gcongr
    _ = _ := by ring

/-- `(I-VK_c)U` and `Ḋ`. -/
theorem odd_small {J m : ℕ} (hJ : 2 * m < J) {q : E3 → ℝ} {M : XR F.R →L[ℂ] XR F.R} (hMq : MulBy M q) (hq0 : ∀ x ∉ ball (0 : E3) F.b, q x = 0) (hq : ∀ x, q (rotZ (Real.pi / J) x) = -q x)
    {e ε : ℝ} (hM : ‖M‖ ≤ e) (h : F.CG * e ≤ 1 / 8) (hε : 0 ≤ ε) {f g f' g' : XR F.R} (hf' : f' ∈ Az (rotZ (Real.pi / J)) F.R J m) (hg' : g' ∈ Az (rotZ (Real.pi / J)) F.R J m)
    (h1 : CSm F ε (f - f')) (h2 : CSm F ε (g - g')) : ‖pair (muR F.R) f (Ddt (Vre F.k F.R) M g)‖ ≤ 4 * e * ε * (‖f‖ + ‖g‖ + ε) := by
  have he : 0 ≤ e := (norm_nonneg _).trans hM
  obtain ⟨Dd, hDd⟩ : ∃ Dd, Dd = Ddt (Vre F.k F.R) M := ⟨_, rfl⟩
  have hS : SRS F.b Dd := by rw [hDd]; exact (Kct_SRS hMq hq0 F.V_le_CG hM h F.CG_nonneg le_rfl zero_le_one).2
  have hn : ‖Dd‖ ≤ 4 * e := by
    rw [hDd, Ddt]; refine (norm_sub_le _ _).trans ?_
    have a1 := (Tp_norm F.V_le_CG hM h F.CG_nonneg).2
    have a2 := (Tp_norm (M := -M) F.V_le_CG (by rw [norm_neg]; exact hM) h F.CG_nonneg).2
    linarith
  have h0 : pair (muR F.R) f' (Dd g') = 0 := by rw [hDd]; exact odd_zero hMq hq F.V_le_CG hM h F.CG_nonneg hJ hf' hg'
  rw [← hDd]
  -- `‖Ḋ(g-g')‖ ≤ 4eε`
  have h3 : ‖Dd (g - g')‖ ≤ 4 * e * ε := by
    obtain ⟨y, hy⟩ : ∃ y, y = Dd (g - g') := ⟨_, rfl⟩
    have b1 : pair (muR F.R) (star y) y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      have : pair (muR F.R) (star y) y = inner ℂ y y := by
        rw [pair_apply, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [star_ae y] with x hx
        rw [hx, RCLike.inner_apply, mul_comm]
      rw [this, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have b2 : pair (muR F.R) (star y) y = pair (muR F.R) (Dd (star y)) (g - g') := by rw [hS.sym, ← hy]
    have b3 := h2 _ (hS.sup (star y))
    rw [← b2, b1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at b3
    have b4 : ‖Dd (star y)‖ ≤ 4 * e * ‖y‖ := by refine (Dd.le_opNorm _).trans ?_; rw [(show ‖star y‖ = ‖y‖ by rw [Lp.norm_def, Lp.norm_def]; congr 1; exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) (by filter_upwards [star_ae y] with x hx; rw [hx, Complex.norm_conj]))]; gcongr
    rw [← hy]
    rcases eq_or_lt_of_le (norm_nonneg y) with h0 | h0
    · rw [← h0]; positivity
    · have : ‖y‖ * ‖y‖ ≤ (4 * e * ε) * ‖y‖ := by
        calc _ = ‖y‖ ^ 2 := (pow_two _).symm
          _ ≤ ε * (4 * e * ‖y‖) := b3.trans (by gcongr)
          _ = _ := by ring
      exact le_of_mul_le_mul_right this h0
  have e1 : pair (muR F.R) f (Dd g) = pair (muR F.R) (Dd g) (f - f') + pair (muR F.R) f (Dd (g - g')) - pair (muR F.R) (Dd (g - g')) (f - f') := by
    rw [pair_symm _ (Dd g), pair_symm _ (Dd (g - g')) (f - f')]
    simp only [map_sub, ContinuousLinearMap.sub_apply, h0]; ring
  rw [e1]
  have c1 := h1 _ (hS.sup g)
  have c2 := h1 _ (hS.sup (g - g'))
  have c3 := pair_le F.R f (Dd (g - g'))
  have c4 : ‖Dd g‖ ≤ 4 * e * ‖g‖ := (Dd.le_opNorm _).trans (by gcongr)
  calc _ ≤ ε * (4 * e * ‖g‖) + ‖f‖ * (4 * e * ε) + ε * (4 * e * ε) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (c1.trans (by gcongr)) (c3.trans (by gcongr)))) (c2.trans (by gcongr)))
    _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.T_tail
#print axioms PaperVerify.IM8.FM.odd_small
