import PaperVerify.IM8StHol

/-!
# Preparation for steerlem: fields at the base point

* `InvOK`: `‖A‖ ≤ 1/2` ⇒ `(I-A)^{-1}` and its bound;
* `star`: complex conjugation on `L²`, and its relation to `V` and `pair`;
* `KB F Kb`: `K_b` is symmetric and real, its range is supported in `B_b`, and `C_G‖K_b‖ ≤ 1/4`;
* for any small operator `K`: `Uc K a = (I-VK)^{-1}h_a`, `Dj Kb j = (I-K_bV)H_b e_j`,
  `yc K j = (I-GK)^{-1}G D_j`, with their equations, bounds and pointwise representatives `Ut, yt`.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8

section inv
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

noncomputable def ivO (A : X →L[ℂ] X) : X →L[ℂ] X := Ring.inverse (1 - A)

theorem ivO_spec {A : X →L[ℂ] X} (hA : ‖A‖ ≤ 1 / 2) :
    (∀ f, ivO A f - A (ivO A f) = f) ∧ (∀ f, ivO A (f - A f) = f) ∧ ∀ f, ‖ivO A f‖ ≤ 2 * ‖f‖ := by
  have hu : IsUnit (1 - A) := isUnit_one_sub_of_norm_lt_one (by linarith)
  have h1 : ∀ f, ivO A f - A (ivO A f) = f := fun f => by
    have := congrArg (fun T : X →L[ℂ] X => T f) (Ring.mul_inverse_cancel _ hu)
    simpa [ivO, sub_mul] using this
  refine ⟨h1, fun f => ?_, fun f => ?_⟩
  · have := congrArg (fun T : X →L[ℂ] X => T f) (Ring.inverse_mul_cancel _ hu)
    have h2 : ivO A ((1 - A) f) = f := this
    rwa [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at h2
  · have h2 := A.le_of_opNorm_le hA (ivO A f)
    have h3 := norm_sub_norm_le (ivO A f) (A (ivO A f))
    rw [h1 f] at h3; linarith

/-- Uniqueness. -/
theorem ivO_uniq {A : X →L[ℂ] X} (hA : ‖A‖ ≤ 1 / 2) {f φ : X} (h : φ = f + A φ) : φ = ivO A f := by
  have h1 : φ - A φ = f := by rw [sub_eq_iff_eq_add]; exact h
  rw [← h1, (ivO_spec hA).2.1]
end inv

/-! ## Complex conjugation -/

theorem star_ae {R : ℝ} (f : XR R) : ((star f : XR R) : E3 → ℂ) =ᵐ[muR R] fun x => (starRingEnd ℂ) ((f : E3 → ℂ) x) := by
  filter_upwards [Lp.coeFn_star f] with x hx
  rw [hx]; rfl

theorem lstar_add {D : ℝ} (f g : XR D) : star (f + g) = star f + star g := by
  apply Lp.ext
  filter_upwards [star_ae (f + g), Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g), star_ae f, star_ae g] with x a1 a2 a3 a4 a5
  rw [a1, a3, a2]
  simp only [Pi.add_apply]
  rw [a4, a5, map_add]

theorem lstar_neg {D : ℝ} (f : XR D) : star (-f) = -star f := by
  apply Lp.ext
  filter_upwards [star_ae (-f), Lp.coeFn_neg f, Lp.coeFn_neg (star f), star_ae f] with x a1 a2 a3 a4
  rw [a1, a3, a2]
  simp only [Pi.neg_apply]
  rw [a4, map_neg]

theorem lstar_smul {D : ℝ} (c : ℂ) (f : XR D) : star (c • f) = (starRingEnd ℂ c) • star f := by
  apply Lp.ext
  filter_upwards [star_ae (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul (starRingEnd ℂ c) (star f), star_ae f] with x a1 a2 a3 a4
  rw [a1, a3, a2]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [a4, map_mul]

theorem lstar_zero {D : ℝ} : star (0 : XR D) = 0 := by
  apply Lp.ext
  filter_upwards [star_ae (0 : XR D), Lp.coeFn_zero ℂ 2 (muR D)] with x a1 a2
  rw [a1, a2]; simp

theorem lstar_sub {D : ℝ} (f g : XR D) : star (f - g) = star f - star g := by
  rw [sub_eq_add_neg, lstar_add, lstar_neg, ← sub_eq_add_neg]

theorem lstar_sum {D : ℝ} {ι : Type*} (s : Finset ι) (f : ι → XR D) : star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lstar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lstar_add, ih]

theorem pair_star {R : ℝ} (f g : XR R) : pair (muR R) (star f) (star g) = (starRingEnd ℂ) (pair (muR R) f g) := by
  rw [pair_apply, pair_apply, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [star_ae f, star_ae g] with x h1 h2
  rw [h1, h2, map_mul]

theorem Vz_star (k R : ℝ) (z : E3) : star (Vz k R z) = Vz k R z := by
  apply Lp.ext
  filter_upwards [star_ae (Vz k R z), Vz_ae k R z] with x h1 h2
  rw [h1, h2, Kre, Complex.conj_ofReal]

theorem V_star (k R : ℝ) (f : XR R) : Vre k R (star f) = star (Vre k R f) := by
  apply Lp.ext
  filter_upwards [Vre_ae k R (star f), star_ae (Vre k R f), Vre_ae k R f] with z h1 h2 h3
  rw [h1, h2, h3, ← pair_star, Vz_star]

theorem hv_star {n : ℕ} (k D R : ℝ) (a : WI n) : star (hv k D R a) = hv k D R a := by
  apply Lp.ext
  filter_upwards [star_ae (hv k D R a), hv_ae k D R a] with x h1 h2
  rw [h1, h2, Complex.conj_ofReal]

/-- Conjugation invariance ⇒ the pairing is real. -/
theorem pair_real {R : ℝ} {f g : XR R} (hf : star f = f) (hg : star g = g) : ((pair (muR R) f g).re : ℂ) = pair (muR R) f g := by
  have h := pair_star f g
  rw [hf, hg] at h
  exact Complex.conj_eq_iff_re.mp h.symm

structure KB (F : FM) (Kb : XR F.R →L[ℂ] XR F.R) : Prop where
  symm : ∀ f g, pair (muR F.R) (Kb f) g = pair (muR F.R) f (Kb g)
  real : ∀ f, Kb (star f) = star (Kb f)
  sup : ∀ f, SupB F.b F.R (Kb f)
  small : F.CG * ‖Kb‖ ≤ 1 / 4

theorem SupB.add {b R : ℝ} {f g : XR R} (hf : SupB b R f) (hg : SupB b R g) : SupB b R (f + g) := by
  filter_upwards [hf, hg, Lp.coeFn_add f g] with w h1 h2 h3 hw
  rw [h3, Pi.add_apply, h1 hw, h2 hw, add_zero]

theorem SupB.smul {b R : ℝ} {f : XR R} (hf : SupB b R f) (c : ℂ) : SupB b R (c • f) := by
  filter_upwards [hf, Lp.coeFn_smul c f] with w h1 h3 hw
  erw [h3, Pi.smul_apply, h1 hw, smul_zero]

theorem SupB.sub {b R : ℝ} {f g : XR R} (hf : SupB b R f) (hg : SupB b R g) : SupB b R (f - g) := by
  filter_upwards [hf, hg, Lp.coeFn_sub f g] with w h1 h2 h3 hw
  rw [h3, Pi.sub_apply, h1 hw, h2 hw, sub_zero]

theorem SupB.zero {b R : ℝ} : SupB b R (0 : XR R) := by
  filter_upwards [Lp.coeFn_zero ℂ 2 (muR R)] with w h _
  rw [h]; rfl

theorem SupB.sum {b R : ℝ} {ι : Type*} (s : Finset ι) {f : ι → XR R} (hf : ∀ i, SupB b R (f i)) : SupB b R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact SupB.zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hf a).add ih

theorem hv_supB {n : ℕ} (k D R : ℝ) (a : WI n) : SupB D R (hv k D R a) := by
  filter_upwards [hv_ae k D R a] with w h hw
  rw [h, hfun, indicator_of_notMem hw]; simp

namespace FM
variable (F : FM) (n : ℕ)

theorem CG_nonneg : 0 ≤ F.CG := add_nonneg (norm_nonneg _) F.CW_nonneg
theorem V_le_CG : ‖Vre F.k F.R‖ ≤ F.CG := le_add_of_nonneg_right F.CW_nonneg

noncomputable def Uc (K : XR F.R →L[ℂ] XR F.R) (a : WI n) : XR F.R := ivO ((Vre F.k F.R).comp K) (F.h n a)

abbrev JJ (n l0 : ℕ) := {a : WI n // (a.1 : ℕ) ≤ l0}

noncomputable def Dj {l0 : ℕ} (Kb : XR F.R →L[ℂ] XR F.R) (j : JJ n l0) : XR F.R := F.hb' n j.1 - Kb (Vre F.k F.R (F.hb' n j.1))

noncomputable def yc {l0 : ℕ} (K Kb : XR F.R →L[ℂ] XR F.R) (j : JJ n l0) : XR F.R := ivO ((F.Gn n).comp K) (F.Gn n (F.Dj n Kb j))

/-- `iΩ`. -/
noncomputable def iO : WI n → ℂ := fun a => Complex.I * F.Om a.1

variable {F n} {K Kb : XR F.R →L[ℂ] XR F.R}

theorem VK_half (hK : F.CG * ‖K‖ ≤ 1 / 2) : ‖(Vre F.k F.R).comp K‖ ≤ 1 / 2 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right F.V_le_CG (norm_nonneg _)).trans hK)

theorem GK_half (hK : F.CG * ‖K‖ ≤ 1 / 2) : ‖(F.Gn n).comp K‖ ≤ 1 / 2 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right (F.Gn_norm n) (norm_nonneg _)).trans hK)

theorem Uc_eq (hK : F.CG * ‖K‖ ≤ 1 / 2) (a : WI n) : F.Uc n K a = F.h n a + Vre F.k F.R (K (F.Uc n K a)) := by
  have := (ivO_spec (VK_half hK)).1 (F.h n a)
  rw [sub_eq_iff_eq_add] at this; exact this

theorem yc_eq (hK : F.CG * ‖K‖ ≤ 1 / 2) {l0 : ℕ} (j : JJ n l0) : F.yc n K Kb j = F.Gn n (K (F.yc n K Kb j) + F.Dj n Kb j) := by
  have := (ivO_spec (GK_half (n := n) hK)).1 (F.Gn n (F.Dj n Kb j))
  rw [sub_eq_iff_eq_add] at this
  rw [map_add, add_comm]; exact this

theorem Uc_norm (hK : F.CG * ‖K‖ ≤ 1 / 2) (a : WI n) : ‖F.Uc n K a‖ ≤ 2 := by
  have := (ivO_spec (VK_half hK)).2.2 (F.h n a)
  rwa [(F.h_on n).1 a, mul_one] at this

theorem Dj_norm (hKb : F.CG * ‖Kb‖ ≤ 1 / 2) {l0 : ℕ} (j : JJ n l0) : ‖F.Dj n Kb j‖ ≤ 2 := by
  have h1 : ‖F.hb' n j.1‖ = 1 := (F.hb_on n).1 j.1
  have h2 := (Vre F.k F.R).le_of_opNorm_le F.V_le_CG (F.hb' n j.1)
  have h3 := Kb.le_opNorm (Vre F.k F.R (F.hb' n j.1))
  rw [h1, mul_one] at h2
  have h4 := norm_sub_le (F.hb' n j.1) (Kb (Vre F.k F.R (F.hb' n j.1)))
  have h5 : ‖Kb‖ * ‖Vre F.k F.R (F.hb' n j.1)‖ ≤ ‖Kb‖ * F.CG := by gcongr
  rw [Dj]; linarith

theorem yc_norm (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKb : F.CG * ‖Kb‖ ≤ 1 / 2) {l0 : ℕ} (j : JJ n l0) : ‖F.yc n K Kb j‖ ≤ 4 * F.CG := by
  have h1 := (ivO_spec (GK_half (n := n) hK)).2.2 (F.Gn n (F.Dj n Kb j))
  have h2 := (F.Gn n).le_of_opNorm_le (F.Gn_norm n) (F.Dj n Kb j)
  have h3 : F.CG * ‖F.Dj n Kb j‖ ≤ F.CG * 2 := by have := F.CG_nonneg; have := Dj_norm hKb j; gcongr
  rw [yc]; linarith

/-- Bound for the source `K y_j + D_j`. -/
theorem src_norm (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKb : F.CG * ‖Kb‖ ≤ 1 / 2) {l0 : ℕ} (j : JJ n l0) : ‖K (F.yc n K Kb j) + F.Dj n Kb j‖ ≤ 4 := by
  have h1 := K.le_opNorm (F.yc n K Kb j)
  have h2 : ‖K‖ * ‖F.yc n K Kb j‖ ≤ ‖K‖ * (4 * F.CG) := by have := yc_norm hK hKb j; gcongr
  have h3 := Dj_norm hKb j
  have h4 := norm_add_le (K (F.yc n K Kb j)) (F.Dj n Kb j)
  linarith

theorem Uc_eqG (hK : F.CG * ‖K‖ ≤ 1 / 2) (a : WI n) :
    F.Uc n K a = ∑ c, (Pi.single a 1 : WI n → ℂ) c • F.h n c + F.Gw n (fun _ => 0) (K (F.Uc n K a)) := by
  classical
  erw [← F.V_eq n, Finset.sum_eq_single a (fun c _ hc => by erw [Pi.single_eq_of_ne hc, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
  exact Uc_eq hK a

theorem yc_eqG (hK : F.CG * ‖K‖ ≤ 1 / 2) {l0 : ℕ} (j : JJ n l0) :
    F.yc n K Kb j = ∑ c, (0 : WI n → ℂ) c • F.h n c + F.Gw n (F.iO n) (K (F.yc n K Kb j) + F.Dj n Kb j) := by
  have h : F.Gw n (F.iO n) = F.Gn n := (F.Gn_eq n).symm
  rw [h, ← yc_eq hK j]; simp

theorem Dj_supB (hKb : KB F Kb) {l0 : ℕ} (j : JJ n l0) : SupB F.b F.R (F.Dj n Kb j) :=
  (hv_supB F.k F.b F.R j.1).sub (hKb.sup _)

theorem _root_.PaperVerify.IM8.KB.half (hKb : KB F Kb) : F.CG * ‖Kb‖ ≤ 1 / 2 := hKb.small.trans (by norm_num)

/-- Reality. -/
theorem Uc_star (hK : F.CG * ‖K‖ ≤ 1 / 2) (hr : ∀ f, K (star f) = star (K f)) (a : WI n) : star (F.Uc n K a) = F.Uc n K a := by
  refine ivO_uniq (VK_half hK) ?_
  conv_lhs => rw [Uc_eq hK a]
  rw [lstar_add, ← V_star, ← hr]
  have : star (F.h n a) = F.h n a := hv_star _ _ _ a
  rw [this]; rfl

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.yc_eqG
#print axioms PaperVerify.IM8.FM.Uc_star
