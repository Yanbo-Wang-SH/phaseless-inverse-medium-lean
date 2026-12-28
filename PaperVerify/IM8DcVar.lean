import PaperVerify.IM8DcTrans
import PaperVerify.IM8DcCoef
import PaperVerify.IM8DcTail2

/-!
# lem:decay: second variation of the scattered waves and of the transmission matrices

`K(τ) = K₀ + τD`, `D` symmetric. `RG = (I-GK₀)^{-1}G`.
* `Psi_jet`: the jet of `Ψ(K₀+τD)` is `(Ψ, RG D Ψ, RG D RG D Ψ)`;
* `Q1 D a c = (y_a, D U_c)`, `Q2 D a c = (y_a, D RG D U_c)`; **`Sg_jet`**: the jet of `𝖲Z(K₀+τD)` is
  `(SgM, Q1·ZM, Q2·ZM)`;
* **`Ug_split`**: `Ug = L·Sg + tail`, where `L = LL_ac` depends only on the inner operator and the jet of the tail
  is `≤ C(1/4)^n‖D‖^j`; `L` differs from `I` by `≤ 4C_G‖K_b‖` (operator norm).
-/

open MeasureTheory Metric Set Matrix Filter Topology

namespace PaperVerify.IM8

/-- `pair` as a real bilinear map. -/
theorem Jt2.pairR {R : ℝ} (f : XR R) {g : ℝ → XR R} {a b c : XR R} (h : Jt2 g a b c) :
    Jt2 (fun τ => pair (muR R) f (g τ)) (pair (muR R) f a) (pair (muR R) f b) (pair (muR R) f c) :=
  Jt2.clm ((pair (muR R) f).restrictScalars ℝ) h

namespace FM
variable (F : FM) (n : ℕ)

/-- `RG = (I-GK)^{-1}G`. -/
noncomputable def RG (K : XR F.R →L[ℂ] XR F.R) : XR F.R →L[ℂ] XR F.R := (ivO ((F.Gn n).comp K)).comp (F.Gn n)

variable {F n} {K Kb : XR F.R →L[ℂ] XR F.R}

theorem RG_norm (hK : F.CG * ‖K‖ ≤ 1 / 2) : ‖F.RG n K‖ ≤ 2 * F.CG := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := F.CG_nonneg; positivity) fun f => ?_
  have h1 := (ivO_spec (GK_half (n := n) hK)).2.2 (F.Gn n f)
  have h2 := (F.Gn n).le_of_opNorm_le (F.Gn_norm n) f
  rw [RG, ContinuousLinearMap.comp_apply]; linarith

theorem RG_sym (hKs : ∀ f g, pair (muR F.R) (K f) g = pair (muR F.R) f (K g)) (hK : F.CG * ‖K‖ ≤ 1 / 2) (f g : XR F.R) :
    pair (muR F.R) (F.RG n K f) g = pair (muR F.R) f (F.RG n K g) := RG_symm hKs hK f g

/-- `Ψ(K+D) = Ψ(K) + RG D Ψ(K+D)`. -/
theorem Psi_step (hK : F.CG * ‖K‖ ≤ 1 / 2) {D : XR F.R →L[ℂ] XR F.R} (hD : F.CG * ‖K + D‖ ≤ 1 / 2) (b : WI n) :
    F.Psi n (K + D) b = F.Psi n K b + F.RG n K (D (F.Psi n (K + D) b)) := by
  obtain ⟨p, hp⟩ : ∃ p, p = F.Psi n (K + D) b := ⟨_, rfl⟩
  have h1 := Psi_eq (n := n) hD b
  rw [← hp, ContinuousLinearMap.add_apply, map_add] at h1
  have h2 : p = (F.h n b + F.Gn n (D p)) + ((F.Gn n).comp K) p := by
    conv_lhs => rw [h1]
    rw [ContinuousLinearMap.comp_apply]; abel
  have h3 := ivO_uniq (GK_half hK) h2
  rw [map_add] at h3
  rw [← hp]; exact h3

/-- `C_G‖K₀+τD‖ ≤ 1/2` (`τ` small). -/
theorem small_near (hK : F.CG * ‖K‖ ≤ 1 / 4) (D : XR F.R →L[ℂ] XR F.R) : ∀ᶠ τ : ℝ in 𝓝 0, F.CG * ‖K + τ • D‖ ≤ 1 / 2 := by
  have hc : Continuous fun τ : ℝ => F.CG * ‖K + τ • D‖ := by fun_prop
  have h1 := hc.tendsto 0
  rw [show K + (0 : ℝ) • D = K by rw [show (0 : ℝ) • D = 0 by ext1 f; simp, add_zero]] at h1
  filter_upwards [h1.eventually (gt_mem_nhds (by linarith : F.CG * ‖K‖ < 1 / 2))] with τ h
  exact h.le

theorem Psi_jet (hK : F.CG * ‖K‖ ≤ 1 / 4) (D : XR F.R →L[ℂ] XR F.R) (b : WI n) :
    Jt2 (fun τ : ℝ => F.Psi n (K + τ • D) b) (F.Psi n K b) (F.RG n K (D (F.Psi n K b))) (F.RG n K (D (F.RG n K (D (F.Psi n K b))))) := by
  have hK' : F.CG * ‖K‖ ≤ 1 / 2 := hK.trans (by norm_num)
  obtain ⟨T, hT⟩ : ∃ T : XR F.R →L[ℂ] XR F.R, T = (F.RG n K).comp D := ⟨_, rfl⟩
  have hTa : ∀ f, F.RG n K (D f) = T f := fun f => by rw [hT]; rfl
  simp only [hTa]
  refine Jt2.of_big (C := ‖T‖ ^ 3 * 2) ?_
  filter_upwards [small_near hK D] with τ hτ
  obtain ⟨p, hp⟩ : ∃ p, p = F.Psi n (K + τ • D) b := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = F.Psi n K b := ⟨_, rfl⟩
  have h1 : p = q + τ • T p := by
    have := Psi_step hK' hτ b
    rw [← hp, ← hq] at this
    have e : F.RG n K ((τ • D) p) = τ • T p := by
      rw [ContinuousLinearMap.smul_apply, (F.RG n K).map_smul_of_tower, hTa]
    rw [e] at this; exact this
  have hTs : ∀ (c : ℝ) f, T (c • f) = c • T f := fun c f => T.map_smul_of_tower c f
  have h2 : p - (q + τ • T q + τ ^ 2 • T (T q)) = τ ^ 3 • T (T (T p)) := by
    have e1 : T p = T q + τ • T (T p) := by conv_lhs => rw [h1]
                                            rw [map_add, hTs]
    have e2 : T (T p) = T (T q) + τ • T (T (T p)) := by conv_lhs => rw [e1]
                                                        rw [map_add, hTs]
    have e3 : p = q + τ • (T q + τ • (T (T q) + τ • T (T (T p)))) := by rw [← e2, ← e1]; exact h1
    conv_lhs => rw [e3]
    module
  rw [← hp, ← hq, h2, norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]
  have h3 : ‖p‖ ≤ 2 := by rw [hp]; exact Psi_norm hτ b
  have h4 : ‖T (T (T p))‖ ≤ ‖T‖ ^ 3 * 2 := by
    calc ‖T (T (T p))‖ ≤ ‖T‖ * (‖T‖ * (‖T‖ * ‖p‖)) :=
          (T.le_opNorm _).trans (by gcongr; exact (T.le_opNorm _).trans (by gcongr; exact T.le_opNorm _))
      _ ≤ ‖T‖ * (‖T‖ * (‖T‖ * 2)) := by gcongr
      _ = _ := by ring
  gcongr

variable (F n)
noncomputable def Q1 (K Kb D : XR F.R →L[ℂ] XR F.R) : Matrix (WI n) (WI n) ℂ := Matrix.of fun a c => pair (muR F.R) (F.yy n K Kb a) (D (F.Uc n K c))
noncomputable def Q2 (K Kb D : XR F.R →L[ℂ] XR F.R) : Matrix (WI n) (WI n) ℂ :=
  Matrix.of fun a c => pair (muR F.R) (F.yy n K Kb a) (D (F.RG n K (D (F.Uc n K c))))
variable {F n}

/-- The jet of `(d_a, Ψ_b)`. -/
theorem pPsi_jet (hKs : ∀ f g, pair (muR F.R) (K f) g = pair (muR F.R) f (K g)) (hK : F.CG * ‖K‖ ≤ 1 / 4) (D : XR F.R →L[ℂ] XR F.R) (d : XR F.R) (b : WI n) :
    Jt2 (fun τ : ℝ => pair (muR F.R) d (F.Psi n (K + τ • D) b)) (pair (muR F.R) d (F.Psi n K b)) (pair (muR F.R) (F.RG n K d) (D (F.Psi n K b)))
      (pair (muR F.R) (F.RG n K d) (D (F.RG n K (D (F.Psi n K b))))) := by
  have hK' : F.CG * ‖K‖ ≤ 1 / 2 := hK.trans (by norm_num)
  have h := Jt2.pairR d (Psi_jet hK D b)
  rwa [← RG_sym hKs hK', ← RG_sym hKs hK'] at h

/-- **`𝖲Z(K₀+τD)`**. -/
theorem Sg_jet (hKs : ∀ f g, pair (muR F.R) (K f) g = pair (muR F.R) f (K g)) (hK : F.CG * ‖K‖ ≤ 1 / 4) (D : XR F.R →L[ℂ] XR F.R) (a b : WI n) :
    Jt2 (fun τ : ℝ => SgM F n (K + τ • D) Kb a b) (SgM F n K Kb a b) ((Q1 F n K Kb D * ZM F n K) a b) ((Q2 F n K Kb D * ZM F n K) a b) := by
  have hK' : F.CG * ‖K‖ ≤ 1 / 2 := hK.trans (by norm_num)
  have h := pPsi_jet hKs hK D (F.Dd n Kb a) b
  have e1 : pair (muR F.R) (F.RG n K (F.Dd n Kb a)) (D (F.Psi n K b)) = (Q1 F n K Kb D * ZM F n K) a b := by
    rw [Psi_UZ hK' b, map_sum, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
  have e2 : pair (muR F.R) (F.RG n K (F.Dd n Kb a)) (D (F.RG n K (D (F.Psi n K b)))) = (Q2 F n K Kb D * ZM F n K) a b := by
    rw [Psi_UZ hK' b, map_sum, map_sum, map_sum, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
  rw [e1, e2] at h
  exact h

/-! ### `Ug = L·Sg + tail` -/

variable (F n)
/-- `q_a = (I-K_bV)^{-1}h^b_a`. -/
noncomputable def qa (Kb : XR F.R →L[ℂ] XR F.R) (a : WI n) : XR F.R := ivO (Kb.comp (Vre F.k F.R)) (F.hb' n a)
/-- `L_{ac} = (h^b_c, q_a)`. -/
noncomputable def Lb (Kb : XR F.R →L[ℂ] XR F.R) : Matrix (WI n) (WI n) ℝ := Matrix.of fun a c => (pair (muR F.R) (F.hb' n c) (F.qa n Kb a)).re
/-- `q_a^⊥ = q_a - Σ_c L_{ac}h^b_c`. -/
noncomputable def qp (Kb : XR F.R →L[ℂ] XR F.R) (a : WI n) : XR F.R := F.qa n Kb a - ∑ c, (F.Lb n Kb a c : ℂ) • F.hb' n c
variable {F n}

theorem KbV_half (hKb : KB F Kb) : ‖Kb.comp (Vre F.k F.R)‖ ≤ 1 / 4 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left F.V_le_CG (norm_nonneg _)).trans (by rw [mul_comm]; exact hKb.small))

theorem hb_star (c : WI n) : star (F.hb' n c) = F.hb' n c := hv_star _ _ _ _

theorem qa_star (hKb : KB F Kb) (a : WI n) : star (F.qa n Kb a) = F.qa n Kb a := by
  have h2 := (KbV_half hKb).trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)
  have h1 : F.qa n Kb a = F.hb' n a + (Kb.comp (Vre F.k F.R)) (F.qa n Kb a) := by
    have := (ivO_spec h2).1 (F.hb' n a); rw [sub_eq_iff_eq_add] at this; exact this
  refine ivO_uniq h2 ?_
  conv_lhs => rw [h1]
  rw [lstar_add, hb_star, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, V_star, hKb.real]

theorem Lb_eq (hKb : KB F Kb) (a c : WI n) : (F.Lb n Kb a c : ℂ) = pair (muR F.R) (F.hb' n c) (F.qa n Kb a) := pair_real (hb_star c) (qa_star hKb a)

theorem qp_perp (hKb : KB F Kb) (a c : WI n) : pair (muR F.R) (F.hb' n c) (F.qp n Kb a) = 0 := by
  rw [qp, map_sub, map_sum, ← Lb_eq hKb]
  simp_rw [map_smul, hb_pair, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

theorem qa_supB (hKb : KB F Kb) (a : WI n) : SupB F.b F.R (F.qa n Kb a) := by
  have h2 := (KbV_half hKb).trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)
  have h1 : F.qa n Kb a = F.hb' n a + (Kb.comp (Vre F.k F.R)) (F.qa n Kb a) := by
    have := (ivO_spec h2).1 (F.hb' n a); rw [sub_eq_iff_eq_add] at this; exact this
  rw [h1]; exact (hv_supB _ _ _ _).add (hKb.sup _)

theorem qp_supB (hKb : KB F Kb) (a : WI n) : SupB F.b F.R (F.qp n Kb a) := (qa_supB hKb a).sub (SupB.sum _ fun c => (hv_supB _ _ _ _).smul _)

theorem qa_norm (hKb : KB F Kb) (a : WI n) : ‖F.qa n Kb a‖ ≤ 2 := by
  have := (ivO_spec ((KbV_half hKb).trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2))).2.2 (F.hb' n a)
  rwa [(F.hb_on n).1 a, mul_one] at this

theorem card_WI' : (Fintype.card (WI n) : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by exact_mod_cast WI_card n

theorem Lb_abs (hKb : KB F Kb) (a c : WI n) : |F.Lb n Kb a c| ≤ 2 := by
  have h1 : |F.Lb n Kb a c| ≤ ‖pair (muR F.R) (F.hb' n c) (F.qa n Kb a)‖ := Complex.abs_re_le_norm _
  refine h1.trans ((pair_le _ _ _).trans ?_)
  rw [(F.hb_on n).1 c, one_mul]; exact qa_norm hKb a

theorem qp_norm (hKb : KB F Kb) (a : WI n) : ‖F.qp n Kb a‖ ≤ 4 * ((n : ℝ) + 1) ^ 4 := by
  have h1 : ‖∑ c, (F.Lb n Kb a c : ℂ) • F.hb' n c‖ ≤ ∑ _c : WI n, 2 := norm_sum_le_of_le _ fun c _ => by
    rw [norm_smul, (F.hb_on n).1 c, mul_one, Complex.norm_real]; exact Lb_abs hKb a c
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 := card_WI' (n := n)
  have h3 := norm_sub_le (F.qa n Kb a) (∑ c, (F.Lb n Kb a c : ℂ) • F.hb' n c)
  have h4 := qa_norm hKb a
  have h5 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := one_le_pow₀ (by have := n.cast_nonneg (α := ℝ); linarith)
  rw [qp]; linarith

/-- Transposes of `(I-VK_b)` and `(I-K_bV)^{-1}`: `h^b_a = q_a - K_bVq_a`, so `(h^b_a,g) = (q_a, g - VK_bg)`;
`(D_c, g) = (h^b_c, g - VK_bg)`. Hence `(h^b_a,g) = Σ_c L_{ac}(D_c,g) + (q_a^⊥, g - VK_bg)`. -/
theorem hb_split (hKb : KB F Kb) (a : WI n) (g : XR F.R) :
    pair (muR F.R) (F.hb' n a) g = ∑ c, (F.Lb n Kb a c : ℂ) * pair (muR F.R) (F.Dd n Kb c) g + pair (muR F.R) (F.qp n Kb a) (g - Vre F.k F.R (Kb g)) := by
  have h2 := (KbV_half hKb).trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)
  have h1 : F.hb' n a = F.qa n Kb a - Kb (Vre F.k F.R (F.qa n Kb a)) := ((ivO_spec h2).1 (F.hb' n a)).symm
  have ht : ∀ φ g, pair (muR F.R) (φ - Kb (Vre F.k F.R φ)) g = pair (muR F.R) φ (g - Vre F.k F.R (Kb g)) := fun φ g => by
    rw [map_sub, map_sub, ContinuousLinearMap.sub_apply, hKb.symm, Vre_symm]
  have h3 : ∀ c, pair (muR F.R) (F.Dd n Kb c) g = pair (muR F.R) (F.hb' n c) (g - Vre F.k F.R (Kb g)) := fun c => ht _ _
  simp_rw [h3]
  conv_lhs => rw [h1, ht]
  have h4 : F.qa n Kb a = ∑ c, (F.Lb n Kb a c : ℂ) • F.hb' n c + F.qp n Kb a := by rw [qp]; abel
  conv_lhs => rw [h4]
  rw [map_add, ContinuousLinearMap.add_apply, map_sum, ContinuousLinearMap.sum_apply]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.Psi_jet
#print axioms PaperVerify.IM8.FM.Sg_jet
#print axioms PaperVerify.IM8.FM.hb_split
