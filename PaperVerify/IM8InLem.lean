import PaperVerify.IM8InDual

/-!
# lem:inner

* `TT_pert`: dependence of the inner field on the operator: `|T_a(K₁) - T_a(K₂)| ≤ C‖K₁-K₂‖`;
* **`lem_inner`**: if `‖𝒜c‖ = 1` then `‖P‖ ≤ Θ` (in the paper `Θ = E₄₆/E₁₁`). The inner operator is
  `K_b = K_c + (u_i + x) + H_bYH_bᵗ`.
  `(|aᵗPa| ≤ Q4^{-l}|a|²)` is the conclusion of lem:decay and enters as a hypothesis.
-/

open MeasureTheory Metric Set Matrix Filter Topology
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8
namespace FM

theorem TT_pert (F : FM) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n l0 : ℕ) (K₁ K₂ Kb : XR F.R →L[ℂ] XR F.R), F.CG * ‖K₁‖ ≤ 1 / 2 → F.CG * ‖K₂‖ ≤ 1 / 2 → ∀ (z : E3) (a : WI n),
    |F.TT n (l0 := l0) K₁ Kb z (Sum.inl a) - F.TT n (l0 := l0) K₂ Kb z (Sum.inl a)| ≤ C * ‖K₁ - K₂‖ := by
  obtain ⟨CV, hCV, HV⟩ := Vz_norm F.k F.R
  have hCG := F.CG_pos
  refine ⟨CV * 4, by positivity, fun n l0 K₁ K₂ Kb h1 h2 z a => ?_⟩
  obtain ⟨u1, hu1⟩ : ∃ u1, u1 = F.Uc n K₁ a := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u2, u2 = F.Uc n K₂ a := ⟨_, rfl⟩
  have e1 : u1 - u2 = ((Vre F.k F.R).comp K₂) (u1 - u2) + Vre F.k F.R ((K₁ - K₂) u1) := by
    have a1 := Uc_eq h1 (n := n) a
    have a2 := Uc_eq h2 (n := n) a
    rw [← hu1] at a1; rw [← hu2] at a2
    conv_lhs => rw [a1, a2]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply]; simp only [map_sub]; abel
  have n1 : ‖u1‖ ≤ 2 := by rw [hu1]; exact Uc_norm h1 a
  have e2 : u1 - u2 = ivO ((Vre F.k F.R).comp K₂) (Vre F.k F.R ((K₁ - K₂) u1)) := ivO_uniq (VK_half h2) (by (conv_lhs => rw [e1]); rw [add_comm])
  have n2 : ‖u1 - u2‖ ≤ 4 * F.CG * ‖K₁ - K₂‖ := by
    rw [e2]
    refine ((ivO_spec (VK_half h2)).2.2 _).trans ?_
    have b1 := (Vre F.k F.R).le_of_opNorm_le F.V_le_CG ((K₁ - K₂) u1)
    have b2 : ‖(K₁ - K₂) u1‖ ≤ ‖K₁ - K₂‖ * 2 := ((K₁ - K₂).le_opNorm _).trans (by gcongr)
    calc _ ≤ 2 * (F.CG * (‖K₁ - K₂‖ * 2)) := by gcongr; exact b1.trans (by gcongr)
      _ = _ := by ring
  have e3 : F.TT n (l0 := l0) K₁ Kb z (Sum.inl a) - F.TT n (l0 := l0) K₂ Kb z (Sum.inl a) = (pair (muR F.R) (Vz F.k F.R z) ((K₁ - K₂) u1 + K₂ (u1 - u2))).re := by
    have c1 : F.TT n (l0 := l0) K₁ Kb z (Sum.inl a) = (F.Ut n K₁ a z).re := rfl
    have c2 : F.TT n (l0 := l0) K₂ Kb z (Sum.inl a) = (F.Ut n K₂ a z).re := rfl
    rw [c1, c2, Ut0_eq, Ut0_eq, ← hu1, ← hu2, ← Complex.sub_re, add_sub_add_left_eq_sub, ← map_sub]
    congr 2; rw [ContinuousLinearMap.sub_apply, map_sub]; abel
  rw [e3]
  refine (Complex.abs_re_le_norm _).trans ((pair_le _ _ _).trans ?_)
  have n3 : ‖(K₁ - K₂) u1 + K₂ (u1 - u2)‖ ≤ 4 * ‖K₁ - K₂‖ := by
    have b1 : ‖(K₁ - K₂) u1‖ ≤ ‖K₁ - K₂‖ * 2 := ((K₁ - K₂).le_opNorm _).trans (by gcongr)
    have b2 : ‖K₂ (u1 - u2)‖ ≤ 2 * ‖K₁ - K₂‖ := by
      calc _ ≤ ‖K₂‖ * ‖u1 - u2‖ := K₂.le_opNorm _
        _ ≤ (2 * F.CG)⁻¹ * (4 * F.CG * ‖K₁ - K₂‖) := by have := K_le h2; gcongr
        _ = _ := by field_simp; norm_num
    exact (norm_add_le _ _).trans (by linarith)
  calc _ ≤ CV * (4 * ‖K₁ - K₂‖) := by gcongr; exact HV z
    _ = _ := by ring

/-- Perturbation of the density. -/
theorem dens_pert (F : FM) (hbR : F.b ≤ F.R / 100) {s : ℝ} (hs : 3 / 2 < s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 8 ≤ n → ∀ K₁ K₂ Kc : XR F.R →L[ℂ] XR F.R, KB F Kc → F.CG * ‖K₁‖ ≤ 1 / 2 → F.CG * ‖K₂‖ ≤ 1 / 2 →
    ∀ P : Matrix (WI n) (WI n) ℝ, (∀ a b, |P a b| ≤ 1) → ∀ x : shell s (shA F.R n),
      |∫ z, (iF x.1 z).re * dens K₁ Kc (Np (l0 := 0) P) z| ≤ |∫ z, (iF x.1 z).re * dens K₂ Kc (Np (l0 := 0) P) z| + C * (n : ℝ) ^ 20 * ‖K₁ - K₂‖ * ‖x‖ := by
  obtain ⟨C1, hC1, H1⟩ := TT_pert F
  obtain ⟨Ca, δa, hCa, -, -, HA⟩ := all_bds F hbR
  have hCs := Cs_nonneg s
  obtain ⟨V, hV⟩ : ∃ V, V = volume.real (closedBall (0 : E3) F.R) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; exact measureReal_nonneg
  refine ⟨512 * Ca * C1 * Cs s * V, by positivity, fun n hn K₁ K₂ Kc hKc h1 h2 P hP x => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hcard := card_WI (n := n) (by omega)
  have hR := F.hR
  obtain ⟨B, hB⟩ : ∃ B, B = Ca * (n : ℝ) ^ 12 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = C1 * ‖K₁ - K₂‖ := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hdz : ∀ (K : XR F.R →L[ℂ] XR F.R) z, z ∉ Sc F.R → dens K Kc (Np (l0 := 0) P) z = 0 := fun K z hz => by rw [dens, ite_eq_right hz]
  have hds : ∀ (K : XR F.R →L[ℂ] XR F.R) z, z ∈ Sc F.R → dens K Kc (Np (l0 := 0) P) z =
      (fun a => F.TT n (l0 := 0) K Kc z (Sum.inl a)) ⬝ᵥ (P *ᵥ fun a => F.TT n (l0 := 0) K Kc z (Sum.inl a)) := fun K z hz => by rw [dens, ite_eq_left hz, np_sum]
  have hTb : ∀ K : XR F.R →L[ℂ] XR F.R, F.CG * ‖K‖ ≤ 1 / 2 → ∀ z ∈ Sc F.R, ∀ a, |F.TT n (l0 := 0) K Kc z (Sum.inl a)| ≤ B := fun K hK z hz a => by
    have hz0 : z ≠ 0 := fun h => by have := hz.1; rw [h, norm_zero] at this; linarith
    rw [TT_phf, hB]; exact (Complex.abs_re_le_norm _).trans ((HA n 0 (by omega) Kc hKc).1 K hK (Sum.inl a) z hz0 hz.2)
  have hbig : ∀ K : XR F.R →L[ℂ] XR F.R, F.CG * ‖K‖ ≤ 1 / 2 → Bg F.R (dens K Kc (Np (l0 := 0) P)) := fun K hK => by
    refine ⟨dens_meas K Kc _, ⟨256 * (n : ℝ) ^ 8 * (B * B), by positivity, fun z => ?_⟩, fun z hz => hdz K z fun h => hz (by rw [mem_closedBall_zero_iff]; exact h.2)⟩
    by_cases hz : z ∈ Sc F.R
    · rw [hds K z hz, dotProduct]
      calc _ ≤ ∑ _a : WI n, ∑ _b : WI n, B * B := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
            rw [mulVec, dotProduct, Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            rw [abs_mul, abs_mul]
            have := hTb K hK z hz a; have := hTb K hK z hz b; have := hP a b
            calc _ ≤ B * (1 * B) := by gcongr
              _ = _ := by ring)
        _ = (Fintype.card (WI n) : ℝ) * (Fintype.card (WI n) : ℝ) * (B * B) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ (16 * (n : ℝ) ^ 4) * (16 * (n : ℝ) ^ 4) * (B * B) := by gcongr
        _ = _ := by ring
    · rw [hdz K z hz, abs_zero]; positivity
  have hdiff : ∀ z, |dens K₁ Kc (Np (l0 := 0) P) z - dens K₂ Kc (Np (l0 := 0) P) z| ≤ 256 * (n : ℝ) ^ 8 * (2 * B * e) := by
    intro z
    by_cases hz : z ∈ Sc F.R
    · rw [hds K₁ z hz, hds K₂ z hz, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ _a : WI n, ∑ _b : WI n, 2 * B * e := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
            rw [mulVec, mulVec, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
            obtain ⟨x1, hx1⟩ : ∃ x1, x1 = F.TT n (l0 := 0) K₁ Kc z (Sum.inl a) := ⟨_, rfl⟩
            obtain ⟨x2, hx2⟩ : ∃ x2, x2 = F.TT n (l0 := 0) K₂ Kc z (Sum.inl a) := ⟨_, rfl⟩
            obtain ⟨y1, hy1⟩ : ∃ y1, y1 = F.TT n (l0 := 0) K₁ Kc z (Sum.inl b) := ⟨_, rfl⟩
            obtain ⟨y2, hy2⟩ : ∃ y2, y2 = F.TT n (l0 := 0) K₂ Kc z (Sum.inl b) := ⟨_, rfl⟩
            have b1 : |x1 - x2| ≤ e := by rw [hx1, hx2, he]; exact H1 n 0 K₁ K₂ Kc h1 h2 z a
            have b2 : |y1 - y2| ≤ e := by rw [hy1, hy2, he]; exact H1 n 0 K₁ K₂ Kc h1 h2 z b
            have b3 : |y1| ≤ B := by rw [hy1]; exact hTb K₁ h1 z hz b
            have b4 : |x2| ≤ B := by rw [hx2]; exact hTb K₂ h2 z hz a
            have b5 := hP a b
            rw [← hx1, ← hx2, ← hy1, ← hy2]
            have e1 : x1 * (P a b * y1) - x2 * (P a b * y2) = (x1 - x2) * (P a b * y1) + x2 * (P a b * (y1 - y2)) := by ring
            rw [e1]; refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul, abs_mul]
            calc _ ≤ e * (1 * B) + B * (1 * e) := by gcongr
              _ = _ := by ring)
        _ = (Fintype.card (WI n) : ℝ) * (Fintype.card (WI n) : ℝ) * (2 * B * e) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ (16 * (n : ℝ) ^ 4) * (16 * (n : ℝ) ^ 4) * (2 * B * e) := by gcongr
        _ = _ := by ring
    · rw [hdz K₁ z hz, hdz K₂ z hz, sub_self, abs_zero]; positivity
  have i1 := ell_int hs (hbig K₁ h1) x
  have i2 := ell_int hs (hbig K₂ h2) x
  have hI : |(∫ z, (iF x.1 z).re * dens K₁ Kc (Np (l0 := 0) P) z) - ∫ z, (iF x.1 z).re * dens K₂ Kc (Np (l0 := 0) P) z| ≤ Cs s * ‖x‖ * (256 * (n : ℝ) ^ 8 * (2 * B * e)) * V := by
    refine (le_of_eq (congrArg abs (integral_sub i1 i2).symm)).trans ?_
    have e1 : ∀ z, (iF x.1 z).re * dens K₁ Kc (Np (l0 := 0) P) z - (iF x.1 z).re * dens K₂ Kc (Np (l0 := 0) P) z =
        (iF x.1 z).re * (dens K₁ Kc (Np (l0 := 0) P) z - dens K₂ Kc (Np (l0 := 0) P) z) := fun z => by ring
    simp_rw [e1]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : E3) F.R) fun z hz => by
      have h3 : z ∉ Sc F.R := fun h => hz (by rw [mem_closedBall_zero_iff]; exact h.2)
      rw [hdz K₁ z h3, hdz K₂ z h3, sub_self, mul_zero], ← Real.norm_eq_abs, hV]
    refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun z _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans (iF_bd hs x.1 z)) (hdiff z) (abs_nonneg _) (by positivity)
  have h3 := abs_sub_abs_le_abs_sub (∫ z, (iF x.1 z).re * dens K₁ Kc (Np (l0 := 0) P) z) (∫ z, (iF x.1 z).re * dens K₂ Kc (Np (l0 := 0) P) z)

  have h4 : Cs s * ‖x‖ * (256 * (n : ℝ) ^ 8 * (2 * B * e)) * V = 512 * Ca * C1 * Cs s * V * (n : ℝ) ^ 20 * ‖K₁ - K₂‖ * ‖x‖ := by rw [hB, he]; ring
  have h6 : |∫ z, (iF x.1 z).re * dens K₁ Kc (Np (l0 := 0) P) z| ≤ |∫ z, (iF x.1 z).re * dens K₂ Kc (Np (l0 := 0) P) z| + Cs s * ‖x‖ * (256 * (n : ℝ) ^ 8 * (2 * B * e)) * V := by linarith
  rw [h4] at h6
  exact h6

/-- Data of the inner shell: `K_b = K_c + (u_i + x)·+ H_bYH_bᵗ` (on the inner model). -/
structure Inner (F : FM) (rc : ℝ) (h0 : 0 < rc) (h1 : rc ≤ F.b) (Φ : Prof) (s : ℝ) (n : ℕ) (𝒩 : Finset E3) (p : ℝ) (Kc : XR F.b →L[ℂ] XR F.b) (Ky : XR F.b →L[ℂ] XR F.b)
    (Kb : XR F.R →L[ℂ] XR F.R) (x : E3 → ℝ) : Prop where
  kc : KB (F.inn rc h0 h1) Kc
  mul : ∀ f, ((Ky - Kc) f : E3 → ℂ) =ᵐ[muR F.b] fun z => ((Φ.us 𝒩 (Real.exp (-p)) (Real.exp (-(nuP s * p))) z + x z : ℝ) : ℂ) * (f : E3 → ℂ) z
  half : (F.inn rc h0 h1).CG * ‖Ky‖ ≤ 1 / 2
  halfb : (F.inn rc h0 h1).CG * ‖F.Kin Kb‖ ≤ 1 / 2

/-- Inner scales: `p = p₄₃`, `p₁ = p₄₄`, `p₂ = p₄₅`; `N, J₀, K` are `p₂₀, p₃₀, p₃₂`. -/
structure InSc (Km κ : ℝ) (n N J0 K : ℕ) (g p p₁ p₂ Θ Q : ℝ) : Prop where
  s0 : InS κ n N J0 K g p
  a1 : Km * (1 + Real.log n) ≤ p
  a2 : Km * p ≤ p₁
  a3 : Km * p₁ ≤ p₂
  a4 : 4 * Real.exp p₂ ≤ Θ
  a5 : Km * (n : ℝ) ^ 10 * (Q / Θ + 1) ≤ Real.exp g

set_option maxHeartbeats 1000000 in
/-- **lem:inner**. -/
theorem lem_inner (F : FM) (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) (Φ : Prof) {s : ℝ} (hs : 3 / 2 < s) (C₀ : ℝ) (aN : ℕ) (hC₀ : 1 ≤ C₀) (rc : ℝ) (h0 : 0 < rc) (h1 : rc ≤ F.b / 100)
    (h1' : rc ≤ F.b) {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc4 : c₀ ≤ 4) :
    ∃ Km κ₀ ε₀ : ℝ, 1 ≤ Km ∧ 0 < κ₀ ∧ 0 < ε₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N J0 Kk : ℕ) (g p p₁ p₂ Θ Q : ℝ), InSc Km κ n N J0 Kk g p p₁ p₂ Θ Q → 0 ≤ Q →
    ∀ 𝒩 : Finset E3, (∀ w ∈ 𝒩, ‖w‖ = F.b * (1 - 2 / n)) → (∀ w ∈ 𝒩, ∀ w' ∈ 𝒩, w' ≠ w → (n : ℝ) ^ (-10 : ℤ) ≤ dist w w') →
      (∀ x : E3, ‖x‖ = F.b * (1 - 2 / n) → ∃ w ∈ 𝒩, dist w x ≤ (n : ℝ) ^ (-10 : ℤ)) → (𝒩.card : ℝ) ≤ C₀ * (n : ℝ) ^ aN →
    ∀ k ≤ 2 * n ^ 4, ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j, (M j)ᵀ = M j) → (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (β lam : ℝ), lam = Real.exp (-(c₀ * n / 4)) →
      ∀ c : Fin k → ℝ, ∀ K Kb : XR F.R →L[ℂ] XR F.R,
      ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β (shA F.b n)) lam K j‖ = 1 → KB F Kb → F.CG * ‖K‖ ≤ 1 / 2 →
      (∀ p q, pair (muR F.R) (K p) q = pair (muR F.R) p (K q)) → (∀ f, K (star f) = star (K f)) → OutK (K - Kb) →
      ∀ (Kc Ky : XR F.b →L[ℂ] XR F.b) (x : E3 → ℝ), Inner F rc h0 h1' Φ s n 𝒩 p Kc Ky Kb x → ‖Kc‖ ≤ ε₀ → Measurable x → (∀ z, |x z| ≤ Real.exp (-p₂)) →
        Km * (n : ℝ) ^ 20 * ‖Ky - F.Kin Kb‖ ≤ Real.exp (-p₂) →
      ∀ P : Matrix (WI n) (WI n) ℝ, P = SM F n K Kb * reM (ZM F n K * (∑ j, (c j : ℂ) • M j) * (ZM F n K)ᵀ) * (SM F n K Kb)ᵀ →
      (∀ (l : ℕ) (a : WI n → ℝ), (∀ i, (i.1 : ℕ) < l → a i = 0) → |a ⬝ᵥ (P *ᵥ a)| ≤ Q * (1 / 4) ^ l * (a ⬝ᵥ a)) →
      Real.sqrt (fs P) ≤ Θ := by
  classical
  have hbb : (F.inn rc h0 h1').b ≤ (F.inn rc h0 h1').R / 100 := h1
  have hR1' : (F.inn rc h0 h1').R ≤ 1 := F.hbR.trans hR1
  obtain ⟨K1, c1, n₁, hK1, hc1, hn₁, H1⟩ := near_small (F.inn rc h0 h1') hbb Φ hs C₀ aN hC₀
  obtain ⟨K2, n₂, hK2, hn₂, H2⟩ := near_sphere (F.inn rc h0 h1') hbb hR1' hc1
  have hc2 : 0 < min c1 1 / 2 := by positivity
  have hc21 : min c1 1 / 2 ≤ 1 := by have := min_le_right c1 1; linarith
  obtain ⟨κ₀, ε₀, Cg, hκ₀, hε₀, hCg, H3⟩ := inner_core (F.inn rc h0 h1') hbb hR1' hc2 hc21
  obtain ⟨n₄, hn₄, H4⟩ := in_dual F hbR hs hCM hc4
  obtain ⟨C5, hC5, H5⟩ := dens_pert (F.inn rc h0 h1') hbb hs
  refine ⟨K1 + K2 + Cg + 2 * C5, κ₀, ε₀, by linarith, hκ₀, hε₀, fun κ hκ0 hκ => ?_⟩
  obtain ⟨n₃, H3'⟩ := H3 κ hκ0 hκ
  refine ⟨max (max n₁ n₂) (max n₃ n₄), fun n hn N J0 Kk g p p₁ p₂ Θ Q hSc hQ 𝒩 hN1 hN2 hN3 hN4 k hk M hMs hM β lam hlam c K Kb hcn hKb hK hKs hKr hO Kc Ky x hI hKcs hxm hxb hKy P hP hdec => ?_⟩
  have hn1' : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2' : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3' : n₃ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4' : n₄ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn8 : 8 ≤ n := hn₁.trans hn1'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hL : 0 ≤ 1 + Real.log n := by have := Real.log_nonneg hn1; linarith
  have hp0 : 0 ≤ p := le_trans (by positivity) hSc.a1
  have hp10 : 0 ≤ p₁ := le_trans (by positivity) hSc.a2
  have hp20 : 0 ≤ p₂ := le_trans (by positivity) hSc.a3
  have hΘ : 0 < Θ := lt_of_lt_of_le (by positivity) hSc.a4
  by_contra hcon
  push_neg at hcon
  obtain ⟨m, hm⟩ : ∃ m, m = Real.sqrt (fs P) := ⟨_, rfl⟩
  rw [← hm] at hcon
  have hm0 : 0 < m := hΘ.trans hcon
  have hfs0 : 0 ≤ fs P := by unfold fs; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hm2 : m ^ 2 = fs P := by rw [hm, Real.sq_sqrt hfs0]
  obtain ⟨Pt, hPt⟩ : ∃ Pt, Pt = m⁻¹ • P := ⟨_, rfl⟩
  have hPt1 : fs Pt = 1 := by
    have : fs Pt = (m⁻¹) ^ 2 * fs P := by
      rw [hPt, fs, fs, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_pow]
    rw [this, ← hm2, ← mul_pow, inv_mul_cancel₀ hm0.ne', one_pow]
  have hPs : Pᵀ = P := by
    have h1 : (∑ j, (c j : ℂ) • M j)ᵀ = ∑ j, (c j : ℂ) • M j := by
      rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_smul, hMs]
    have h2 : (reM (ZM F n K * (∑ j, (c j : ℂ) • M j) * (ZM F n K)ᵀ))ᵀ = reM (ZM F n K * (∑ j, (c j : ℂ) • M j) * (ZM F n K)ᵀ) := by
      rw [← reM_t, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h1, Matrix.mul_assoc]
    rw [hP, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, h2, Matrix.mul_assoc] <;> simp only [Matrix.mul_assoc]
  have hPts : Ptᵀ = Pt := by rw [hPt, Matrix.transpose_smul, hPs]
  have hPte : ∀ a b, |Pt a b| ≤ 1 := fun a b => by
    have h1 : Pt a b ^ 2 ≤ 1 := by
      rw [← hPt1, fs]
      exact (Finset.single_le_sum (f := fun j => Pt a j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, Pt i j ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a))
    exact (sq_le_one_iff_abs_le_one _).mp h1
  -- dual norm
  have hdual : ∀ f : shell s (shA F.b n), |∫ z, (iF f.1 z).re * dens (F := F.inn rc h0 h1') Ky Kc (Np (l0 := 0) Pt) z| ≤ Real.exp (-p₂) * ‖f‖ := by
    intro f
    have a1 := H4 rc h0 h1' h1 n hn4' k hk M hMs hM β lam hlam c K Kb hcn hKb hK hKs hKr hO hI.halfb Kc hI.kc f
    rw [← hP] at a1
    have a2 := H5 n hn8 Ky (F.Kin Kb) Kc hI.kc hI.half hI.halfb Pt hPte f
    have a3 : ∫ z, (iF f.1 z).re * dens (F := F.inn rc h0 h1') (F.Kin Kb) Kc (Np (l0 := 0) Pt) z =
        m⁻¹ * ∫ z, (iF f.1 z).re * ((fun a => (F.inn rc h0 h1').TT n (l0 := 0) (F.Kin Kb) Kc z (Sum.inl a)) ⬝ᵥ (P *ᵥ fun a => (F.inn rc h0 h1').TT n (l0 := 0) (F.Kin Kb) Kc z (Sum.inl a))) := by
      rw [← integral_const_mul]; congr 1; funext z
      by_cases hz : z ∈ Sc (F.inn rc h0 h1').R
      · simp only [dens]; rw [ite_eq_left hz, np_sum, hPt, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
      · have h3 : iF f.1 z = 0 := f.2.2 z fun hA => hz (shA_sub F.hb hn8 hA)
        rw [h3, Complex.zero_re, zero_mul, zero_mul, mul_zero]
    refine a2.trans ?_
    rw [a3, abs_mul, abs_of_pos (inv_pos.mpr hm0)]
    have b1 : m⁻¹ * |∫ z, (iF f.1 z).re * ((fun a => (F.inn rc h0 h1').TT n (l0 := 0) (F.Kin Kb) Kc z (Sum.inl a)) ⬝ᵥ (P *ᵥ fun a => (F.inn rc h0 h1').TT n (l0 := 0) (F.Kin Kb) Kc z (Sum.inl a)))| ≤
        1 / 2 * Real.exp (-p₂) * ‖f‖ := by
      calc _ ≤ m⁻¹ * (2 * ‖f‖) := by gcongr
        _ = 2 * m⁻¹ * ‖f‖ := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
            have h2 : 4 * Real.exp p₂ ≤ m := hSc.a4.trans hcon.le
            rw [Real.exp_neg]
            have h3 : m⁻¹ ≤ (4 * Real.exp p₂)⁻¹ := inv_anti₀ (by positivity) h2
            rw [mul_inv] at h3; linarith
    have b2 : C5 * (n : ℝ) ^ 20 * ‖Ky - F.Kin Kb‖ * ‖f‖ ≤ 1 / 2 * Real.exp (-p₂) * ‖f‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
      have h2 : 2 * C5 * ((n : ℝ) ^ 20 * ‖Ky - F.Kin Kb‖) ≤ (K1 + K2 + Cg + 2 * C5) * ((n : ℝ) ^ 20 * ‖Ky - F.Kin Kb‖) := by gcongr; linarith
      linarith
    linarith
  -- near the diagonal
  have hnear := H1 n hn1' p p₁ p₂ (le_trans (by gcongr; linarith) hSc.a1) (le_trans (by gcongr; linarith) hSc.a2) (le_trans (by gcongr; linarith) hSc.a3) 𝒩 hN1 hN2 hN4 0 Ky Kc x hI.kc hI.half hxm hxb hI.mul
    (Np (l0 := 0) Pt) (fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> simp only [Np, Sum.elim_inl, Sum.elim_inr]
      have := congrFun (congrFun hPts i) j; rw [Matrix.transpose_apply] at this; exact this.symm) (fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> simp only [Np, Sum.elim_inl, Sum.elim_inr, abs_zero, zero_le_one]
      exact hPte i j) hdual
  have hsph := H2 n hn2' p (le_trans (by gcongr; linarith) hSc.a1) hSc.s0.n6 (𝒩 : Set E3) (fun w hw => hN1 w hw) (fun x hx => hN3 x hx) 0 Kc hI.kc (Np (l0 := 0) Pt) (fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> simp only [Np, Sum.elim_inl, Sum.elim_inr, abs_zero, zero_le_one]
      exact hPte i j) (fun w hw z hz hzw => hnear w hw z hz hzw)
  refine H3' n hn3' N J0 Kk g p (Q / Θ) hSc.s0 (by positivity) (le_trans (by gcongr; linarith) hSc.a5) 0 Kc hI.kc hKcs Pt hPts hPt1 (fun l a ha => ?_) hsph
  rw [hPt, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hm0)]
  have haa : 0 ≤ a ⬝ᵥ a := by rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  calc _ ≤ m⁻¹ * (Q * (1 / 4) ^ l * (a ⬝ᵥ a)) := by gcongr; exact hdec l a ha
    _ ≤ Θ⁻¹ * (Q * (1 / 4) ^ l * (a ⬝ᵥ a)) := by gcongr
    _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.lem_inner
