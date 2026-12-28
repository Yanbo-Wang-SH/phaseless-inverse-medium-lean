import PaperVerify.IM8DcCoef

/-!
# lem:cyl: fixed frames, (closed), and directional derivatives of the volume

* `row_sub`: `|c·b'| ≤ B‖Σc_jA_j‖` (for all `c`) ⇒ replacing one row of the frame determinant by `b'` gives
  `≤ B·√det Gram`;
* `frame_ex`: an orthonormal frame attaining the volume;
* `closed_vol`: `∂_D g = Σ_i ∂_{f_i} g_i` ((closed), by differentiating the determinant directly, with pairwise
  cancellation);
* **`vol_dir`**: `|∂_D 𝒱| ≤ Σ_i |∂_i g_i|`; `Vol_smooth`: the volume is differentiable.
-/

open Matrix Filter Topology

namespace PaperVerify.IM8

section hil
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem row_sub {k : ℕ} (a : Fin k → E) {e : Fin k → E} (he : Orthonormal ℝ e) (i0 : Fin k) (b' : Fin k → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : Fin k → ℝ, |∑ j, c j * b' j| ≤ B * ‖∑ j, c j • a j‖) : |((frM a e).updateRow i0 b').det| ≤ B * Real.sqrt (Matrix.gram ℝ a).det := by
  classical
  have h1 : ((frM a e).updateRow i0 b').det = ∑ j, cc 1 e i0 a j * b' j := by
    rw [Matrix.det_eq_sum_mul_adjugate_row _ i0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cc, Matrix.updateRow_self, Matrix.adjugate_apply, Matrix.updateRow_idem]; ring
  rw [h1]
  refine (h _).trans (mul_le_mul_of_nonneg_left ?_ hB)
  refine mov_bound he i0 (fun i hi => ?_) (Real.sqrt_nonneg _) fun x _ hx => ?_
  · rw [cc_inner, frM_dup e hi, mul_zero]
  · rw [cc_inner, one_mul]; exact frM_le a hx

theorem frame_ex {k : ℕ} (a : Fin k → E) (hd : 0 < (Matrix.gram ℝ a).det) :
    ∃ (e : Fin k → E) (σ : ℝ), Orthonormal ℝ e ∧ |σ| = 1 ∧ σ * (frM a e).det = Real.sqrt (Matrix.gram ℝ a).det := by
  classical
  obtain ⟨R, hR⟩ := exists_normalizer (Matrix.posSemidef_gram ℝ a) hd.ne'
  obtain ⟨e, he⟩ : ∃ e : Fin k → E, e = fun j => ∑ i, R i j • a i := ⟨_, rfl⟩
  have h1 : frM a e = Rᵀ * Matrix.gram ℝ a := by
    ext i j
    rw [frM, Matrix.of_apply, he, Matrix.mul_apply, inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_right, Matrix.transpose_apply, Matrix.gram_apply, real_inner_comm]
  have h2 : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro i j
    have h3 := congrFun (congrFun hR i) j
    rw [Matrix.one_apply, ← h1, Matrix.mul_apply] at h3
    rw [← h3]
    have h4 : e j = ∑ l, R l j • a l := by rw [he]
    conv_lhs => rw [h4]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_right, frM, Matrix.of_apply, real_inner_comm]; ring
  have h5 : (frM a e).det ^ 2 = (Matrix.gram ℝ a).det := by
    have h6 := congrArg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h6
    rw [h1, Matrix.det_mul, Matrix.det_transpose]
    linear_combination (Matrix.gram ℝ a).det * h6
  have h7 : Real.sqrt (Matrix.gram ℝ a).det = |(frM a e).det| := by rw [← h5, Real.sqrt_sq_eq_abs]
  rcases le_total 0 (frM a e).det with h | h
  · exact ⟨e, 1, h2, abs_one, by rw [h7, abs_of_nonneg h, one_mul]⟩
  · exact ⟨e, -1, h2, by rw [abs_neg, abs_one], by rw [h7, abs_of_nonpos h]; ring⟩
end hil

/-! ### Derivative of the determinant -/

theorem det_deriv_col {k : ℕ} {M : ℝ → Matrix (Fin k) (Fin k) ℝ} {M' : Matrix (Fin k) (Fin k) ℝ} {t : ℝ} (h : ∀ i j, HasDerivAt (fun τ => M τ i j) (M' i j) t) :
    HasDerivAt (fun τ => (M τ).det) (∑ l, ((M t).updateCol l fun i => M' i l).det) t := by
  classical
  have h1 : ∀ σ : Equiv.Perm (Fin k), HasDerivAt (fun τ => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M τ (σ i) i)
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ l, (∏ j ∈ Finset.univ.erase l, M t (σ j) j) • M' (σ l) l) t := fun σ =>
    (HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i τ => M τ (σ i) i) fun i _ => h (σ i) i).const_mul _
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => h1 σ
  have e1 : (fun τ => (M τ).det) = fun τ => ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M τ (σ i) i := by
    funext τ; rw [Matrix.det_apply']
  rw [e1]
  refine h2.congr_deriv ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Matrix.updateCol_self, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]

theorem det_deriv {k : ℕ} {M : ℝ → Matrix (Fin k) (Fin k) ℝ} {M' : Matrix (Fin k) (Fin k) ℝ} {t : ℝ} (h : ∀ i j, HasDerivAt (fun τ => M τ i j) (M' i j) t) :
    HasDerivAt (fun τ => (M τ).det) (∑ l, ((M t).updateRow l (M' l)).det) t := by
  classical
  have h1 := det_deriv_col (M := fun τ => (M τ)ᵀ) (M' := M'ᵀ) (t := t) fun i j => h j i
  have e1 : (fun τ => ((M τ)ᵀ).det) = fun τ => (M τ).det := by funext τ; exact Matrix.det_transpose _
  rw [e1] at h1
  refine h1.congr_deriv (Finset.sum_congr rfl fun l _ => ?_)
  rw [← Matrix.det_transpose, Matrix.updateCol_transpose, Matrix.transpose_transpose]
  rfl

/-- Determinants with two rows interchanged cancel in pairs. -/
theorem pair_cancel {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (w : Fin k → Fin k → Fin k → ℝ) (hw : ∀ i l, w i l = w l i) :
    ∑ i, ∑ l ∈ Finset.univ.erase i, ((M.updateRow i b).updateRow l (w i l)).det = 0 := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : Fin k → Fin k → ℝ, X = fun i l => if l = i then 0 else ((M.updateRow i b).updateRow l (w i l)).det := ⟨_, rfl⟩
  have h1 : ∀ i, ∑ l ∈ Finset.univ.erase i, ((M.updateRow i b).updateRow l (w i l)).det = ∑ l, X i l := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ (X i) (Finset.mem_univ i)]
    have : X i i = 0 := by rw [hX]; simp
    rw [this, zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hX]; dsimp only; rw [ite_eq_right (Finset.ne_of_mem_erase hl)]
  have h2 : ∀ i l, X i l = -X l i := by
    intro i l
    rw [hX]; dsimp only
    by_cases h : l = i
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      have h3 := Matrix.det_permute (Equiv.swap i l) ((M.updateRow i b).updateRow l (w i l))
      rw [Equiv.Perm.sign_swap (Ne.symm h)] at h3
      have h4 : ((M.updateRow i b).updateRow l (w i l)).submatrix (Equiv.swap i l) id = (M.updateRow l b).updateRow i (w l i) := by
        ext r c
        rw [Matrix.submatrix_apply, id]
        by_cases hr : r = i
        · subst hr; rw [Equiv.swap_apply_left, Matrix.updateRow_self, Matrix.updateRow_self, hw]
        · by_cases hr2 : r = l
          · subst hr2
            rw [Equiv.swap_apply_right, Matrix.updateRow_ne (Ne.symm h), Matrix.updateRow_self, Matrix.updateRow_ne hr, Matrix.updateRow_self]
          · rw [Equiv.swap_apply_of_ne_of_ne hr hr2, Matrix.updateRow_ne hr2, Matrix.updateRow_ne hr, Matrix.updateRow_ne hr, Matrix.updateRow_ne hr2]
      rw [h4] at h3
      rw [h3]; simp
  simp_rw [h1]
  have h5 : ∑ i, ∑ l, X i l = -∑ i, ∑ l, X i l := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => h2 i l
  linarith

section alg
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]

/-- `d²T`. -/
noncomputable def ddT (G K f f' : 𝔄) : 𝔄 :=
  Ring.inverse (1 - K * G) * f' * (Ring.inverse (1 - G * K) * G) * f * Ring.inverse (1 - G * K) +
    Ring.inverse (1 - K * G) * f * (Ring.inverse (1 - G * K) * G) * f' * Ring.inverse (1 - G * K)

theorem ddT_symm (G K f f' : 𝔄) : ddT G K f f' = ddT G K f' f := by rw [ddT, ddT, add_comm]

theorem push_G {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) : G * Ring.inverse (1 - K * G) = Ring.inverse (1 - G * K) * G := by
  have h1 := Ring.mul_inverse_cancel _ (unit_sub (KG_le h).1)
  have h2 := Ring.inverse_mul_cancel _ (unit_sub (KG_le h).2)
  calc G * Ring.inverse (1 - K * G) = Ring.inverse (1 - G * K) * (1 - G * K) * (G * Ring.inverse (1 - K * G)) := by rw [h2, one_mul]
    _ = Ring.inverse (1 - G * K) * G * ((1 - K * G) * Ring.inverse (1 - K * G)) := by noncomm_ring
    _ = _ := by rw [h1, mul_one]

theorem inv_line {X Y : 𝔄} (hX : ‖X‖ ≤ 1 / 2) {φ : ℝ → 𝔄} (h0 : φ 0 = 1 - X) (h : HasDerivAt φ (-Y) 0) :
    HasDerivAt (fun τ => Ring.inverse (φ τ)) (Ring.inverse (1 - X) * Y * Ring.inverse (1 - X)) 0 := by
  obtain ⟨u, hu⟩ := unit_sub hX
  have h1 : HasFDerivAt (Ring.inverse : 𝔄 → 𝔄) (-ContinuousLinearMap.mulLeftRight ℝ 𝔄 ↑u⁻¹ ↑u⁻¹) (φ 0) := by rw [h0, ← hu]; exact hasFDerivAt_ringInverse u
  have h2 := h1.comp_hasDerivAt (0 : ℝ) h
  refine h2.congr_deriv ?_
  rw [← hu, Ring.inverse_unit]
  simp [mul_assoc]

theorem dTn_line {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) (f f' : 𝔄) : HasDerivAt (fun τ : ℝ => dTn G (K + τ • f') f) (ddT G K f f') 0 := by
  have hl : HasDerivAt (fun τ : ℝ => K + τ • f') f' 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const f').const_add K
    simpa using this
  have a1 : HasDerivAt (fun τ : ℝ => 1 - (K + τ • f') * G) (-(f' * G)) 0 := by
    have := (hl.mul_const G).const_sub 1
    simpa using this
  have a2 : HasDerivAt (fun τ : ℝ => 1 - G * (K + τ • f')) (-(G * f')) 0 := by
    have := (hl.const_mul G).const_sub 1
    simpa using this
  have b1 := inv_line (KG_le h).1 (by simp) a1
  have b2 := inv_line (KG_le h).2 (by simp) a2
  have b3 := (b1.mul_const f).mul b2
  refine b3.congr_deriv ?_
  simp only [zero_smul, add_zero]
  have hp := push_G h
  rw [ddT]
  have e1 : Ring.inverse (1 - K * G) * (f' * G) * Ring.inverse (1 - K * G) = Ring.inverse (1 - K * G) * f' * (Ring.inverse (1 - G * K) * G) := by
    rw [← hp]; noncomm_ring
  rw [e1]; noncomm_ring

/-- **(closed)**. -/
theorem closed_vol {k : ℕ} {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (f : Fin k → 𝔄) (ν : Fin k → Fin k → ℝ) (D : 𝔄)
    {M : 𝔄 → Matrix (Fin k) (Fin k) ℝ} (hM : M = fun K => Matrix.of fun i j => (Λ j (dTn G K (f i))).re + ν i j) {b : 𝔄 → Fin k → ℝ} (hb : b = fun K j => (Λ j (dTn G K D)).re) :
    ∃ (g' : ℝ) (γ' : Fin k → ℝ), HasDerivAt (fun τ : ℝ => (M (K + τ • D)).det) g' 0 ∧
      (∀ i, HasDerivAt (fun τ : ℝ => ((M (K + τ • f i)).updateRow i (b (K + τ • f i))).det) (γ' i) 0) ∧ g' = ∑ i, γ' i := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : 𝔄 → 𝔄 → Fin k → ℝ, S = fun f f' j => (Λ j (ddT G K f f')).re := ⟨_, rfl⟩
  have hSs : ∀ f f', S f f' = S f' f := fun f f' => by rw [hS]; funext j; dsimp only; rw [ddT_symm]
  have hL : ∀ (j : Fin k) (f f' : 𝔄), HasDerivAt (fun τ : ℝ => (Λ j (dTn G (K + τ • f') f)).re) (S f f' j) 0 := by
    intro j f f'
    have h1 := ((Complex.reCLM.comp ((Λ j).restrictScalars ℝ)).hasFDerivAt (x := dTn G (K + (0 : ℝ) • f') f)).comp_hasDerivAt (0 : ℝ) (dTn_line h f f')
    rw [hS]; exact h1
  have hMd : ∀ (f' : 𝔄) (i j : Fin k), HasDerivAt (fun τ : ℝ => M (K + τ • f') i j) (S (f i) f' j) 0 := by
    intro f' i j
    simp_rw [hM, Matrix.of_apply]
    exact (hL j (f i) f').add_const _
  have hbd : ∀ (f' : 𝔄) (j : Fin k), HasDerivAt (fun τ : ℝ => b (K + τ • f') j) (S D f' j) 0 := by
    intro f' j; simp_rw [hb]; exact hL j D f'
  have g1 := det_deriv (M := fun τ : ℝ => M (K + τ • D)) (M' := Matrix.of fun i => S (f i) D) (t := 0) fun i j => hMd D i j
  simp only [zero_smul, add_zero] at g1
  obtain ⟨w, hw⟩ : ∃ w : Fin k → Fin k → Fin k → ℝ, w = fun i l => S (f l) (f i) := ⟨_, rfl⟩
  have hwd : ∀ i, HasDerivAt (fun τ : ℝ => ((M (K + τ • f i)).updateRow i (b (K + τ • f i))).det)
      (((M K).updateRow i (S D (f i))).det + ∑ l ∈ Finset.univ.erase i, (((M K).updateRow i (b K)).updateRow l (w i l)).det) 0 := by
    intro i
    have h2 := det_deriv (M := fun τ : ℝ => (M (K + τ • f i)).updateRow i (b (K + τ • f i))) (M' := (Matrix.of fun l => S (f l) (f i)).updateRow i (S D (f i))) (t := 0) (by
      intro r j
      by_cases hr : r = i
      · subst hr; simp only [Matrix.updateRow_self]; exact hbd (f r) j
      · simp only [Matrix.updateRow_ne hr]; exact hMd (f i) r j)
    refine h2.congr_deriv ?_
    simp only [zero_smul, add_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Matrix.updateRow_idem, Matrix.updateRow_self]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hl), hw]; rfl
  refine ⟨_, _, g1, hwd, ?_⟩
  rw [Finset.sum_add_distrib, pair_cancel (M K) (b K) w (fun i l => by rw [hw]; exact hSs _ _), add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  exact hSs _ _

end alg

section vol
variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]
variable {𝔛 : Type*} [NormedAddCommGroup 𝔛] [InnerProductSpace ℝ 𝔛] [CompleteSpace 𝔛]

noncomputable def rzL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] : (E →L[ℝ] ℝ) →L[ℝ] E :=
  LinearMap.mkContinuous { toFun := fun φ => rz φ
                           map_add' := fun φ ψ => by rw [rz, map_add]; rfl
                           map_smul' := fun c φ => by
                             refine ext_inner_right ℝ fun e => ?_
                             rw [rz_inner, RingHom.id_apply, real_inner_smul_left, rz_inner]; rfl } 1 (fun φ => by
    rw [one_mul]; exact (rz_norm φ).le)

theorem cps_smooth {𝔈 : Type*} [NormedAddCommGroup 𝔈] [InnerProductSpace ℝ 𝔈] {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) (Λ : 𝔄 →L[ℂ] ℂ) (κ : 𝔈 →L[ℝ] 𝔄) (μ : 𝔈 →L[ℝ] ℝ) :
    ContDiffAt ℝ 2 (fun K => cps G Λ κ μ K) K := by
  have inv : ∀ X : 𝔄, ‖X‖ ≤ 1 / 2 → ContDiffAt ℂ 2 (fun X : 𝔄 => Ring.inverse (1 - X)) X := by
    intro X hX
    obtain ⟨u, hu⟩ := unit_sub hX
    have h1 : ContDiffAt ℂ 2 (Ring.inverse : 𝔄 → 𝔄) (1 - X) := by rw [← hu]; exact contDiffAt_ringInverse ℂ u
    exact ContDiffAt.comp X h1 (contDiffAt_const.sub contDiffAt_id)
  have h1 : ContDiffAt ℂ 2 (fun K : 𝔄 => Ring.inverse (1 - K * G)) K := ContDiffAt.comp K (g := fun X : 𝔄 => Ring.inverse (1 - X)) (inv _ (KG_le h).1) (contDiffAt_id.mul contDiffAt_const)
  have h2 : ContDiffAt ℂ 2 (fun K : 𝔄 => Ring.inverse (1 - G * K)) K := ContDiffAt.comp K (g := fun X : 𝔄 => Ring.inverse (1 - X)) (inv _ (KG_le h).2) (contDiffAt_const.mul contDiffAt_id)
  have h3 : ContDiffAt ℂ 2 (fun K : 𝔄 => ContinuousLinearMap.mulLeftRight ℂ 𝔄 (Ring.inverse (1 - K * G))) K :=
    have hm : ContDiff ℂ 2 ⇑(ContinuousLinearMap.mulLeftRight ℂ 𝔄) := ContinuousLinearMap.contDiff _
    ContDiffAt.comp K hm.contDiffAt h1
  have h4 := h3.clm_apply h2
  have h5 : ContDiffAt ℂ 2 (fun K : 𝔄 => Th Λ κ (ContinuousLinearMap.mulLeftRight ℂ 𝔄 (Ring.inverse (1 - K * G)) (Ring.inverse (1 - G * K)))) K :=
    have hm : ContDiff ℂ 2 ⇑(Th Λ κ) := ContinuousLinearMap.contDiff _
    ContDiffAt.comp K hm.contDiffAt h4
  exact (h5.add contDiffAt_const).restrict_scalars ℝ

theorem Acol_smooth {k : ℕ} {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) (lam : ℝ) (j : Fin k) :
    ContDiffAt ℝ 2 (fun K => Acol G Λ κ lam K j) K := by
  have h1 := cps_smooth h (Λ j) (kE κ : EE 𝔛 k →L[ℝ] 𝔄) (mE lam j)
  have h2 : ContDiffAt ℝ 2 (fun K => Complex.reCLM.comp (cps G (Λ j) (kE κ : EE 𝔛 k →L[ℝ] 𝔄) (mE lam j) K)) K :=
    ContDiffAt.clm_comp contDiffAt_const h1
  have h3 : ContDiffAt ℝ 2 (fun K => rzL (EE 𝔛 k) (Complex.reCLM.comp (cps G (Λ j) (kE κ : EE 𝔛 k →L[ℝ] 𝔄) (mE lam j) K))) K :=
    ContDiffAt.comp K (g := ⇑(rzL (EE 𝔛 k))) (rzL (EE 𝔛 k)).contDiff.contDiffAt h2
  exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun K' => rfl)

/-- The volume is differentiable. -/
theorem Vol_diff {k : ℕ} {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) {lam : ℝ} (hl : 0 < lam) :
    DifferentiableAt ℝ (fun K => Vol G Λ κ lam K) K := by
  have h0 : ∀ i j, ContDiffAt ℝ 2 (fun K => Matrix.gram ℝ (Acol G Λ κ lam K) i j) K := fun i j => by
    simp_rw [Matrix.gram_apply]; exact (Acol_smooth h Λ κ lam i).inner ℝ (Acol_smooth h Λ κ lam j)
  have h1 : ContDiffAt ℝ 2 (fun K => (Matrix.gram ℝ (Acol G Λ κ lam K)).det) K := by
    simp_rw [Matrix.det_apply]
    refine ContDiffAt.sum fun τ _ => ?_
    have h1 : ContDiffAt ℝ 2 (fun K => ∏ i, Matrix.gram ℝ (Acol G Λ κ lam K) (τ i) i) K := contDiffAt_prod fun i _ => h0 _ _
    exact h1.const_smul _
  have h2 : (Matrix.gram ℝ (Acol G Λ κ lam K)).det ≠ 0 := by
    have h3 := (pow_pos hl k).trans_le (Vol_ge G Λ κ hl K)
    exact (Real.sqrt_pos.mp h3).ne'
  exact (h1.differentiableAt (by norm_num)).sqrt h2

/-- **Directional derivative of the volume**. -/
theorem vol_dir {k : ℕ} {G K : 𝔄} (h : ‖K‖ * ‖G‖ ≤ 1 / 2) (Λ : Fin k → 𝔄 →L[ℂ] ℂ) (κ : 𝔛 →L[ℝ] 𝔄) {lam : ℝ} (hl : 0 < lam) (D : 𝔄) {m : ℝ}
    (H : ∀ (e : Fin k → EE 𝔛 k), Orthonormal ℝ e → ∀ (i : Fin k) (d : ℝ),
      HasDerivAt (fun τ : ℝ => ((frM (Acol G Λ κ lam (K + τ • κ (e i).fst)) e).updateRow i fun j => (Λ j (dTn G (K + τ • κ (e i).fst) D)).re).det) d 0 → |d| ≤ m) :
    |fderiv ℝ (fun K => Vol G Λ κ lam K) K D| ≤ k * m := by
  classical
  have hVp : 0 < Vol G Λ κ lam K := (pow_pos hl k).trans_le (Vol_ge G Λ κ hl K)
  obtain ⟨e, σ, he, hσ, hV⟩ := frame_ex (Acol G Λ κ lam K) (Real.sqrt_pos.mp hVp)
  obtain ⟨g', γ', h1, h2, h3⟩ := closed_vol h Λ (fun i => κ (e i).fst) (fun i j => lam * (e i).snd j) D rfl rfl
  have e1 : ∀ K, (Matrix.of fun i j => (Λ j (dTn G K (κ (e i).fst))).re + lam * (e i).snd j) = frM (Acol G Λ κ lam K) e := fun K => (frM_entry G Λ κ lam K e).symm
  simp only [e1] at h1 h2
  have h4 : ∀ i, |γ' i| ≤ m := fun i => H e he i _ (h2 i)
  have hline : HasDerivAt (fun τ : ℝ => K + τ • D) D 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add K
    simpa using this
  have h5 : HasDerivAt (fun τ : ℝ => Vol G Λ κ lam (K + τ • D)) (fderiv ℝ (fun K => Vol G Λ κ lam K) K D) 0 := by
    have a1 : HasFDerivAt (fun K => Vol G Λ κ lam K) (fderiv ℝ (fun K => Vol G Λ κ lam K) K) (K + (0 : ℝ) • D) := by
      erw [zero_smul, add_zero]; exact (Vol_diff h Λ κ hl).hasFDerivAt
    exact a1.comp_hasDerivAt (0 : ℝ) hline
  have h6 := h5.sub (h1.const_mul σ)
  have h7 : IsLocalMin (fun τ : ℝ => Vol G Λ κ lam (K + τ • D) - σ * (frM (Acol G Λ κ lam (K + τ • D)) e).det) 0 := by
    refine Filter.Eventually.of_forall fun τ => ?_
    simp only [zero_smul, add_zero]
    have a1 : Vol G Λ κ lam K - σ * (frM (Acol G Λ κ lam K) e).det = 0 := by rw [hV]; exact sub_self _
    rw [a1, sub_nonneg]
    have a2 := frM_le (Acol G Λ κ lam (K + τ • D)) he
    calc _ ≤ |σ * (frM (Acol G Λ κ lam (K + τ • D)) e).det| := le_abs_self _
      _ = |(frM (Acol G Λ κ lam (K + τ • D)) e).det| := by rw [abs_mul, hσ, one_mul]
      _ ≤ _ := a2
  have h8 := h7.hasDerivAt_eq_zero h6
  have h9 : fderiv ℝ (fun K => Vol G Λ κ lam K) K D = σ * ∑ i, γ' i := by rw [← h3]; linarith
  rw [h9, abs_mul, hσ, one_mul]
  calc _ ≤ ∑ _i : Fin k, m := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h4 i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end vol

end PaperVerify.IM8

#print axioms PaperVerify.IM8.row_sub
#print axioms PaperVerify.IM8.frame_ex
#print axioms PaperVerify.IM8.closed_vol
#print axioms PaperVerify.IM8.vol_dir
