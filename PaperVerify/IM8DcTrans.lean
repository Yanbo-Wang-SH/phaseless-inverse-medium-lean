import PaperVerify.IM8StFinal
import PaperVerify.IM8FmDiff

/-!
# Concrete form of the transmission matrices (`ss:transmission`, `ss:steering`)

`K` small. `Psi K b = (I-GK)^{-1}h_b`, `Dd a = (I-K_bV)h^b_a` (`a` ranges over `WI n`), `yy K a = (I-GK)^{-1}G D_a`.
* `SgM K = (D_a, Ψ_b)` (`𝖲Z` in the paper), `UgM K = (h^b_a, Ψ_b)`, `SM K = (D_a, U_c)` (`𝖲` in the paper, real),
  `ZM K`;
* **`Psi_UZ`**: `Ψ = UZ`; `SgM_eq`: `SgM = SM·ZM`; `ZM_inv`: `ZM(I - t) = I`;
* **`LamM_dT`**: `tr(M Hᵗ dT[H_bY′H_bᵗ]H) = Σ Y′_{ij}(Ug Mᵗ Ugᵗ)_{ij}`.
-/

open MeasureTheory Metric Set Matrix

namespace PaperVerify.IM8

theorem inv_eq_ivO {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (A : X →L[ℂ] X) : Ring.inverse (1 - A) = ivO A := rfl

namespace FM
variable (F : FM) (n : ℕ)

noncomputable def Psi (K : XR F.R →L[ℂ] XR F.R) (b : WI n) : XR F.R := ivO ((F.Gn n).comp K) (F.h n b)
noncomputable def Dd (Kb : XR F.R →L[ℂ] XR F.R) (a : WI n) : XR F.R := F.hb' n a - Kb (Vre F.k F.R (F.hb' n a))
noncomputable def yy (K Kb : XR F.R →L[ℂ] XR F.R) (a : WI n) : XR F.R := ivO ((F.Gn n).comp K) (F.Gn n (F.Dd n Kb a))
noncomputable def SgM (K Kb : XR F.R →L[ℂ] XR F.R) : Matrix (WI n) (WI n) ℂ := Matrix.of fun a b => pair (muR F.R) (F.Dd n Kb a) (F.Psi n K b)
noncomputable def UgM (K : XR F.R →L[ℂ] XR F.R) : Matrix (WI n) (WI n) ℂ := Matrix.of fun a b => pair (muR F.R) (F.hb' n a) (F.Psi n K b)
noncomputable def SM (K Kb : XR F.R →L[ℂ] XR F.R) : Matrix (WI n) (WI n) ℝ := Matrix.of fun a b => (pair (muR F.R) (F.Dd n Kb a) (F.Uc n K b)).re
noncomputable def tM (K : XR F.R →L[ℂ] XR F.R) : Matrix (WI n) (WI n) ℂ := Matrix.of fun c b => F.iO n c * F.hp n c (K (F.Uc n K b))
noncomputable def ZM (K : XR F.R →L[ℂ] XR F.R) : Matrix (WI n) (WI n) ℂ := Matrix.of fun c b => (if c = b then 1 else 0) + F.iO n c * F.hp n c (K (F.Psi n K b))

variable {F n} {K Kb : XR F.R →L[ℂ] XR F.R}

theorem Dd_eq {l0 : ℕ} (j : JJ n l0) : F.Dd n Kb j.1 = F.Dj n Kb j := rfl
theorem yy_eq {l0 : ℕ} (j : JJ n l0) : F.yy n K Kb j.1 = F.yc n K Kb j := rfl

theorem Dd_star (hKb : KB F Kb) (a : WI n) : star (F.Dd n Kb a) = F.Dd n Kb a := by
  have h : star (F.hb' n a) = F.hb' n a := hv_star _ _ _ _
  rw [Dd, lstar_sub, h, ← hKb.real, ← V_star, h]

theorem Dd_norm (hKb : F.CG * ‖Kb‖ ≤ 1 / 2) (a : WI n) : ‖F.Dd n Kb a‖ ≤ 2 := by
  have h1 : ‖F.hb' n a‖ = 1 := (F.hb_on n).1 a
  have h2 := (Vre F.k F.R).le_of_opNorm_le F.V_le_CG (F.hb' n a)
  have h3 := Kb.le_opNorm (Vre F.k F.R (F.hb' n a))
  rw [h1, mul_one] at h2
  have h4 := norm_sub_le (F.hb' n a) (Kb (Vre F.k F.R (F.hb' n a)))
  have h5 : ‖Kb‖ * ‖Vre F.k F.R (F.hb' n a)‖ ≤ ‖Kb‖ * F.CG := by gcongr
  rw [Dd]; linarith

theorem Dd_supB (hKb : KB F Kb) (a : WI n) : SupB F.b F.R (F.Dd n Kb a) := (hv_supB F.k F.b F.R a).sub (hKb.sup _)

theorem Psi_eq (hK : F.CG * ‖K‖ ≤ 1 / 2) (b : WI n) : F.Psi n K b = F.h n b + F.Gn n (K (F.Psi n K b)) := by
  have := (ivO_spec (GK_half (n := n) hK)).1 (F.h n b)
  rw [sub_eq_iff_eq_add] at this; exact this

theorem Psi_norm (hK : F.CG * ‖K‖ ≤ 1 / 2) (b : WI n) : ‖F.Psi n K b‖ ≤ 2 := by
  have := (ivO_spec (GK_half (n := n) hK)).2.2 (F.h n b)
  rwa [(F.h_on n).1 b, mul_one] at this

theorem Gn_ap (g : XR F.R) : F.Gn n g = Vre F.k F.R g + ∑ c, (F.iO n c * F.hp n c g) • F.h n c := by rw [F.Gn_eq n, Gw_apply]; rfl

theorem Gn_symm (f g : XR F.R) : pair (muR F.R) (F.Gn n f) g = pair (muR F.R) f (F.Gn n g) := by rw [F.Gn_eq n]; exact F.Gw_symm n _ f g

/-- `(I-GK)^{-1}G` is symmetric. -/
theorem RG_symm (hKs : ∀ f g, pair (muR F.R) (K f) g = pair (muR F.R) f (K g)) (hK : F.CG * ‖K‖ ≤ 1 / 2) (f g : XR F.R) :
    pair (muR F.R) (ivO ((F.Gn n).comp K) (F.Gn n f)) g = pair (muR F.R) f (ivO ((F.Gn n).comp K) (F.Gn n g)) := by
  obtain ⟨h1, h2, -⟩ := ivO_spec (GK_half (n := n) hK)
  -- `u = (I-GK)^{-1}Gf = G(f + Ku)`
  obtain ⟨u, hu⟩ : ∃ u, u = ivO ((F.Gn n).comp K) (F.Gn n f) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ivO ((F.Gn n).comp K) (F.Gn n g) := ⟨_, rfl⟩
  have hu1 : u = F.Gn n (f + K u) := by have := h1 (F.Gn n f); rw [← hu, sub_eq_iff_eq_add] at this; rw [map_add]; exact this
  have hw1 : w = F.Gn n (g + K w) := by have := h1 (F.Gn n g); rw [← hw, sub_eq_iff_eq_add] at this; rw [map_add]; exact this
  rw [← hu, ← hw]
  have e1 : pair (muR F.R) u (g + K w) = pair (muR F.R) (f + K u) w := by
    conv_lhs => rw [hu1]
    rw [Gn_symm, ← hw1]
  rw [map_add, map_add, ContinuousLinearMap.add_apply, hKs] at e1
  exact add_right_cancel e1

/-- **`Ψ = UZ`**. -/
theorem Psi_UZ (hK : F.CG * ‖K‖ ≤ 1 / 2) (b : WI n) : F.Psi n K b = ∑ c, ZM F n K c b • F.Uc n K c := by
  refine (ivO_uniq (VK_half hK) (f := ∑ c, ZM F n K c b • F.h n c) ?_).trans ?_
  · have h1 := Psi_eq (n := n) hK b
    rw [Gn_ap] at h1
    conv_lhs => rw [h1]
    have h2 : ∑ c, ZM F n K c b • F.h n c = F.h n b + ∑ c, (F.iO n c * F.hp n c (K (F.Psi n K b))) • F.h n c := by
      simp only [ZM, Matrix.of_apply, add_smul, Finset.sum_add_distrib]
      congr 1; simp [ite_smul]
    rw [h2, ContinuousLinearMap.comp_apply]; abel
  · rw [map_sum]; simp only [map_smul]; rfl

theorem Uc_Psi (hK : F.CG * ‖K‖ ≤ 1 / 2) (b : WI n) : F.Uc n K b = F.Psi n K b - ∑ c, tM F n K c b • F.Psi n K c := by
  have h1 : F.Uc n K b = (F.h n b - ∑ c, tM F n K c b • F.h n c) + ((F.Gn n).comp K) (F.Uc n K b) := by
    rw [ContinuousLinearMap.comp_apply, Gn_ap]
    conv_lhs => rw [Uc_eq hK b]
    have : ∑ c, tM F n K c b • F.h n c = ∑ c, (F.iO n c * F.hp n c (K (F.Uc n K b))) • F.h n c := rfl
    rw [this]; abel
  rw [ivO_uniq (GK_half hK) h1, map_sub, map_sum]; simp only [map_smul]; rfl

/-- `ZM(I - t) = I`. -/
theorem ZM_inv (hK : F.CG * ‖K‖ ≤ 1 / 2) : ZM F n K * (1 - tM F n K) = 1 := by
  classical
  -- `U` is linearly independent
  have hli : ∀ c : WI n → ℂ, ∑ a, c a • F.Uc n K a = 0 → c = 0 := by
    intro c hc
    have h1 : ∑ a, c a • F.h n a = 0 := by
      have h2 : ∀ a, F.h n a = F.Uc n K a - ((Vre F.k F.R).comp K) (F.Uc n K a) := fun a => by
        rw [ContinuousLinearMap.comp_apply, eq_sub_iff_add_eq]; exact (Uc_eq hK a).symm
      simp_rw [h2, smul_sub, ← map_smul]
      rw [Finset.sum_sub_distrib, ← map_sum, hc, map_zero, sub_zero]
    funext a
    have h3 := congrArg (fun x => inner ℂ (F.h n a) x) h1
    simp only [inner_sum, inner_smul_right, inner_zero_right] at h3
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [orthonormal_iff_ite.mp (F.h_on n) a b, ite_eq_right hb.symm, mul_zero]) (by simp),
      orthonormal_iff_ite.mp (F.h_on n) a a, ite_eq_left rfl, mul_one] at h3
    exact h3
  have key : ∀ b, (fun c => (ZM F n K * (1 - tM F n K)) c b - (1 : Matrix (WI n) (WI n) ℂ) c b) = 0 := by
    intro b
    refine hli _ ?_
    simp only [sub_smul, Finset.sum_sub_distrib]
    have h1 : ∑ c, (1 : Matrix (WI n) (WI n) ℂ) c b • F.Uc n K c = F.Uc n K b := by simp [Matrix.one_apply, ite_smul]
    have h2 : ∑ c, (ZM F n K * (1 - tM F n K)) c b • F.Uc n K c = ∑ e, (1 - tM F n K) e b • F.Psi n K e := by
      simp_rw [Psi_UZ hK, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]
    have h3 : ∑ e, (1 - tM F n K) e b • F.Psi n K e = F.Uc n K b := by
      rw [Uc_Psi hK b]
      simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
      congr 1; simp [Matrix.one_apply, ite_smul]
    rw [h1, h2, h3, sub_self]
  ext c b
  exact sub_eq_zero.mp (congrFun (key b) c)

theorem SM_real (hKb : KB F Kb) (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKr : ∀ f, K (star f) = star (K f)) (a b : WI n) :
    (SM F n K Kb a b : ℂ) = pair (muR F.R) (F.Dd n Kb a) (F.Uc n K b) := pair_real (Dd_star hKb a) (Uc_star hK hKr b)

/-- Factorization of `𝖲Z`. -/
theorem SgM_eq (hKb : KB F Kb) (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKr : ∀ f, K (star f) = star (K f)) :
    SgM F n K Kb = (SM F n K Kb).map Complex.ofReal * ZM F n K := by
  ext a b
  rw [Matrix.mul_apply, SgM, Matrix.of_apply, Psi_UZ hK, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul, Matrix.map_apply, SM_real hKb hK hKr, mul_comm]

/-- `(I-KG)^{-1}` and `(I-GK)^{-1}` are transposes of each other. -/
theorem KG_transp (hKs : ∀ f g, pair (muR F.R) (K f) g = pair (muR F.R) f (K g)) (hK : F.CG * ‖K‖ ≤ 1 / 2) (f g : XR F.R) :
    pair (muR F.R) (ivO (K.comp (F.Gn n)) f) g = pair (muR F.R) f (ivO ((F.Gn n).comp K) g) := by
  have hK' : ‖K.comp (F.Gn n)‖ ≤ 1 / 2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left (F.Gn_norm n) (norm_nonneg _)).trans (by rw [mul_comm]; exact hK))
  obtain ⟨u, hu⟩ : ∃ u, u = ivO (K.comp (F.Gn n)) f := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ivO ((F.Gn n).comp K) g := ⟨_, rfl⟩
  have hu1 : f = u - K (F.Gn n u) := by have := (ivO_spec hK').1 f; rw [← hu] at this; exact this.symm
  have hw1 : g = w - F.Gn n (K w) := by have := (ivO_spec (GK_half (n := n) hK)).1 g; rw [← hw] at this; exact this.symm
  rw [← hu, ← hw, hu1, hw1, map_sub, map_sub, ContinuousLinearMap.sub_apply, hKs, Gn_symm]

/-- **Testing `dT[H_bY′H_bᵗ]`**. -/
theorem LamM_dT (hKs : ∀ f g, pair (muR F.R) (K f) g = pair (muR F.R) f (K g)) (hK : F.CG * ‖K‖ ≤ 1 / 2)
    (M : Matrix (WI n) (WI n) ℂ) (Y : SymF n) :
    F.LamM n M (dTn (F.Gn n) K (F.hYh n Y)) = ∑ i, ∑ j, (Y.1 (i, j) : ℂ) * (UgM F n K * Mᵀ * (UgM F n K)ᵀ) i j := by
  have h1 : ∀ a b, inner ℂ (F.h n b) (dTn (F.Gn n) K (F.hYh n Y) (F.h n a)) = ∑ i, ∑ j, (Y.1 (i, j) : ℂ) * (UgM F n K i b * UgM F n K j a) := by
    intro a b
    have e1 : dTn (F.Gn n) K (F.hYh n Y) (F.h n a) = ivO (K.comp (F.Gn n)) (F.hYh n Y (F.Psi n K a)) := rfl
    have e2 : F.hYh n Y (F.Psi n K a) = ∑ i, (∑ j, (Y.1 (i, j) : ℂ) * UgM F n K j a) • F.hb' n i := by
      have : F.hYh n Y = cong (F.hb_on n) (mCLM fun p => Y.1 p) := rfl
      rw [this, cong_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [mCLM_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [UgM, Matrix.of_apply, pair_apply]
      change inner ℂ (F.hb' n j) (F.Psi n K a) = _
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv_ae F.k F.b F.R j] with x h1
      have h1' : (F.hb' n j : E3 → ℂ) x = (hfun F.k F.b j x : ℂ) := h1
      rw [h1', RCLike.inner_apply, Complex.conj_ofReal]; ring
    have e3 : ∀ g, inner ℂ (F.h n b) g = pair (muR F.R) (F.h n b) g := fun g => (F.hp_inner n b g).symm
    rw [e1, e3, pair_symm, KG_transp hKs hK, e2, pair_symm, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : pair (muR F.R) (ivO ((F.Gn n).comp K) (F.h n b)) (F.hb' n i) = UgM F n K i b := by rw [pair_symm]; rfl
    rw [this]; ring
  rw [LamM_apply]
  simp_rw [h1, Matrix.mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have sw : ∀ f : WI n → WI n → WI n → WI n → ℂ, ∑ b, ∑ a, ∑ i, ∑ j, f a b i j = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
    intro f
    have t1 : ∑ b, ∑ a, ∑ i, ∑ j, f a b i j = ∑ x : (WI n × WI n) × (WI n × WI n), f x.1.2 x.1.1 x.2.1 x.2.2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]
    have t2 : ∑ i, ∑ j, ∑ a, ∑ b, f a b i j = ∑ x : (WI n × WI n) × (WI n × WI n), f x.2.1 x.2.2 x.1.1 x.1.2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]
    rw [t1, t2]
    refine Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))) _ _ fun x => rfl
  rw [sw]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.Psi_UZ
#print axioms PaperVerify.IM8.FM.ZM_inv
#print axioms PaperVerify.IM8.FM.LamM_dT
