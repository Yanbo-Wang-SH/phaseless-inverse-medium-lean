import PaperVerify.IM8PmMat
import PaperVerify.IM8PhEnd
import PaperVerify.IM8Riesz
import PaperVerify.IM8LogRatio
import PaperVerify.IM8SmpUpper

/-!
# main, th:rate, cor:preset

* `main_lin`: any `m` real-linear readings `κ_i : C(Γ²;ℂ) → ℂ` with `‖κ_i‖ ≤ 1` (evaluation at pairs of points
  is the special case main; the general case is the core of cor:preset);
* `rate_core`: risk `≤ A L^{-(s-t)}` ⇒ `m ≥ c L^4/(log L)^8`;
* **`th_rate`**, **`cor_preset`**.
-/

open MeasureTheory Metric Set Filter Topology Matrix
open scoped Real ENNReal

namespace PaperVerify.IM8

namespace FM
variable {F : FM} {n : ℕ}

/-- `f(y)_a = ∫ h_aφ_y`. -/
noncomputable def fy (F : FM) (n : ℕ) (y : E3) (a : WI n) : ℂ := F.hp n a (inc F.k F.R y)

theorem fy_sq (y : E3) : ∑ a, ‖F.fy n y a‖ ^ 2 ≤ ‖inc F.k F.R y‖ ^ 2 := by
  have h := (F.h_on n).sum_inner_products_le (x := inc F.k F.R y) (s := Finset.univ)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
  rw [fy, hp_inner]

/-- The matrix of `T` on `H`. -/
noncomputable def Xi (F : FM) (n : ℕ) (T : XR F.R →L[ℂ] XR F.R) : Matrix (WI n) (WI n) ℂ := Matrix.of fun a b => F.hp n a (T (F.h n b))

theorem pt_eq (T : XR F.R →L[ℂ] XR F.R) (x y : E3) : F.pt n T x y = ∑ a, ∑ b, F.fy n x a * F.Xi n T a b * F.fy n y b := by
  rw [pt, PH, PH, map_sum, map_sum, map_sum]
  simp only [ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    first
      | (change F.fy n y b * (F.fy n x a * F.Xi n T a b) = _; ring)
      | (change F.fy n x a * (F.fy n y b * F.Xi n T a b) = _; ring)

theorem LamM_tr (M : Matrix (WI n) (WI n) ℂ) (T : XR F.R →L[ℂ] XR F.R) : F.LamM n M T = (M * F.Xi n T).trace := by
  rw [LamM_apply, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Xi, Matrix.of_apply, hp_inner]

theorem TK_xi_symm {K : XR F.R →L[ℂ] XR F.R} (hKs : ∀ f g, pair (muR F.R) (K f) g = pair (muR F.R) f (K g)) (hK : ‖(F.Gn n).comp K‖ ≤ 1 / 2) : (F.Xi n (TK (F.Gn n) K))ᵀ = F.Xi n (TK (F.Gn n) K) := by
  ext a b
  have h := sym_res (G := F.Gn n) (K := K) Gn_symm hKs hK (F.h n a) (F.h n b)
  rw [Matrix.transpose_apply, Xi, Matrix.of_apply, Matrix.of_apply]
  change pair (muR F.R) (F.h n b) (K (ivO ((F.Gn n).comp K) (F.h n a))) = pair (muR F.R) (F.h n a) (K (ivO ((F.Gn n).comp K) (F.h n b)))
  rw [pair_symm, h]

set_option maxHeartbeats 1000000 in
theorem fy_cont {Γ : Set E3} {d₀ : ℝ} (hd : 0 < d₀) (hR : F.R ≤ d₀ / 2) (hΓ : ∀ y ∈ Γ, d₀ ≤ ‖y‖) (a : WI n) : Continuous fun y : Γ => F.fy n (y : E3) a := by
  have hi : Integrable (F.h n a : E3 → ℂ) (muR F.R) := (Lp.memLp (F.h n a)).integrable (by norm_num)
  have e : (fun y : Γ => F.fy n (y : E3) a) = fun y : Γ => ∫ z, (F.h n a : E3 → ℂ) z * PhiK F.k ((y : E3), z) ∂(muR F.R) := by
    funext y
    rw [fy, hp, pair_apply]
    refine integral_congr_ae ?_
    filter_upwards [inc_ae (k := F.k) hd hR (hΓ y y.2)] with z hz
    rw [hz]
  rw [e]
  refine continuous_of_dominated (bound := fun z => ‖(F.h n a : E3 → ℂ) z‖ * (d₀ / 2)⁻¹) (fun y => ?_) (fun y => ?_) (hi.norm.mul_const _) ?_
  · exact hi.aestronglyMeasurable.mul ((PhiK_measurable F.k).comp_measurable measurable_prodMk_left).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure E3)) (measurableSet_ball (x := (0 : E3)) (ε := F.R))] with z hz
    rw [mem_ball_zero_iff] at hz
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_PhiK_le F.k _).trans ?_
    rw [Real.rpow_neg_one]
    apply inv_anti₀ (by positivity)
    have := norm_sub_norm_le (y : E3) z; have := hΓ y y.2
    change d₀ / 2 ≤ ‖(y : E3) - z‖; linarith
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure E3)) (measurableSet_ball (x := (0 : E3)) (ε := F.R))] with z hz
    rw [mem_ball_zero_iff] at hz
    refine continuous_const.mul ?_
    have h1 : Continuous fun y : Γ => ‖(y : E3) - z‖ := (continuous_subtype_val.sub continuous_const).norm
    have hne : ∀ y : Γ, ((4 * Real.pi * ‖(y : E3) - z‖ : ℝ) : ℂ) ≠ 0 := fun y => by
      have := norm_sub_norm_le (y : E3) z; have := hΓ y y.2
      have h2 : 0 < ‖(y : E3) - z‖ := by linarith
      have := Real.pi_pos
      exact_mod_cast (by positivity : 4 * Real.pi * ‖(y : E3) - z‖ ≠ 0)
    simp only [PhiK]
    refine Continuous.div ?_ ?_ hne
    · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul h1)).mul continuous_const)
    · exact Complex.continuous_ofReal.comp (continuous_const.mul h1)

end FM

theorem dbl_cs {ι : Type*} [Fintype ι] (u w : ι → ℂ) (X : Matrix ι ι ℂ) {U W : ℝ} (hU : 0 ≤ U) (hW : 0 ≤ W) (hu : ∑ a, ‖u a‖ ^ 2 ≤ U ^ 2) (hw : ∑ a, ‖w a‖ ^ 2 ≤ W ^ 2) :
    ‖∑ a, ∑ b, u a * X a b * w b‖ ≤ U * W * Real.sqrt (∑ a, ∑ b, ‖X a b‖ ^ 2) := by
  calc _ ≤ ∑ a, ∑ b, (‖u a‖ * ‖w b‖) * ‖X a b‖ := norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ => le_of_eq (by rw [norm_mul, norm_mul]; ring)
    _ = ∑ p : ι × ι, (‖u p.1‖ * ‖w p.2‖) * ‖X p.1 p.2‖ := by rw [Fintype.sum_prod_type]
    _ ≤ Real.sqrt (∑ p : ι × ι, (‖u p.1‖ * ‖w p.2‖) ^ 2) * Real.sqrt (∑ p : ι × ι, ‖X p.1 p.2‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ (U * W) * Real.sqrt (∑ a, ∑ b, ‖X a b‖ ^ 2) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        gcongr
        rw [Real.sqrt_le_left (by positivity), mul_pow]
        have e : ∑ a, ∑ b, (‖u a‖ * ‖w b‖) ^ 2 = (∑ a, ‖u a‖ ^ 2) * ∑ b, ‖w b‖ ^ 2 := by
          rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_pow]
        rw [e]
        exact mul_le_mul hu hw (Finset.sum_nonneg fun b _ => sq_nonneg _) (by positivity)

namespace Setup
variable {S : Setup}

instance : CompactSpace S.Γ := isCompact_iff_compactSpace.mp S.hΓ.compact

/-- `W_q ∈ C(Γ²;ℂ)`. -/
noncomputable def WC (S : Setup) (q : S.KK) : C(S.Γ × S.Γ, ℂ) := ⟨S.WΓ q, S.WΓ_cont q⟩

theorem WC_ap (q : S.KK) (x : S.Γ × S.Γ) : S.WC q x = S.WΓ q x := rfl

set_option maxHeartbeats 1000000 in
/-- **main (linear readings)**. -/
theorem main_lin (S : Setup) (h0 : (0 : E3) ∈ interior S.K) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {t : ℝ} (ht0 : 0 ≤ t) (hts : t < S.s) :
    ∃ ct C : ℝ, 0 < ct ∧ 0 ≤ C ∧ ∀ η : ℝ, 0 < η → ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ ∀ n ≥ n₀, ∀ m : ℕ, 1 ≤ m → (m : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 →
      ∀ κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ, (∀ i, ‖κ i‖ ≤ 1) → ∃ (J : ℕ) (qp qm : S.KK), 1 ≤ J ∧ (J : ℝ) ≤ η * n ∧ qp ∈ S.KP ∧ qm ∈ S.KP ∧
        (∀ i, ‖κ i (S.WC qp) - κ i (S.WC qm)‖ ≤ C * Real.exp (-n)) ∧ ct * (J : ℝ) ^ (-(S.s - t)) ≤ hsN t (fun x => qp.1 x - qm.1 x) := by
  classical
  obtain ⟨F, d₀, B, hg⟩ := geo_ex S h0
  have hBK : ball (0 : E3) F.R ⊆ S.K := ball_subset_closedBall.trans hg.hK
  obtain ⟨d₁, hd₁, hsep⟩ := S.sep
  obtain ⟨Cp, εp, hCp, hεp, HP⟩ := F.phys_end S.hDm S.hD (hBK.trans S.hKD) hg.hd hg.hRd hg.hΓ hd₁ hsep
  have hR2 : F.R ≤ d₀ / 2 := by have := hg.hRd; have := hg.hd; linarith
  obtain ⟨ct, hct, HM⟩ := mat_core S hσ hM hg ht0 hts
  obtain ⟨Φ0, hΦ0⟩ : ∃ Φ0 : ℝ, Φ0 = (measureUnivNNReal (muR F.R) : ℝ) ^ ((2 : ENNReal).toReal)⁻¹ * (d₀ / 2)⁻¹ := ⟨_, rfl⟩
  have hd := hg.hd
  have hΦ00 : 0 ≤ Φ0 := by rw [hΦ0]; positivity
  have hinc : ∀ y ∈ S.Γ, ‖inc F.k F.R y‖ ≤ Φ0 := fun y hy => by rw [hΦ0]; exact inc_norm hg.hd hR2 (hg.hΓ y hy).1
  have hCG := F.CG_nonneg
  refine ⟨ct, 2 * Cp + 2, hct, by positivity, fun η hη => ?_⟩
  obtain ⟨δ, n₀, hδ, HM⟩ := HM (Φ0 ^ 2) (min εp (1 / (2 * (F.CG + 1)))) η (by positivity) (lt_min hεp (by positivity)) hη
  refine ⟨δ, n₀, hδ, fun n hn m hm hmδ κ hκ => ?_⟩
  -- from the matrix to the field
  let P : Matrix (WI n) (WI n) ℂ → C(S.Γ × S.Γ, ℂ) := fun X => ⟨fun x => ∑ a, ∑ b, F.fy n (x.1 : E3) a * X a b * F.fy n (x.2 : E3) b, by
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact (((FM.fy_cont hg.hd hR2 (fun y hy => (hg.hΓ y hy).1) a).comp continuous_fst).mul continuous_const).mul ((FM.fy_cont hg.hd hR2 (fun y hy => (hg.hΓ y hy).1) b).comp continuous_snd)⟩
  have hPv : ∀ X x, P X x = ∑ a, ∑ b, F.fy n (x.1 : E3) a * X a b * F.fy n (x.2 : E3) b := fun X x => rfl
  have hPn : ∀ X, ‖P X‖ ≤ Φ0 ^ 2 * Real.sqrt (∑ a, ∑ b, ‖X a b‖ ^ 2) := fun X => by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    rw [hPv, pow_two]
    exact dbl_cs _ _ X hΦ00 hΦ00 ((FM.fy_sq _).trans (by gcongr; exact hinc _ x.1.2)) ((FM.fy_sq _).trans (by gcongr; exact hinc _ x.2.2))
  let PL : Matrix (WI n) (WI n) ℂ →ₗ[ℝ] C(S.Γ × S.Γ, ℂ) :=
    { toFun := P
      map_add' := fun X Y => by
        ext x; rw [ContinuousMap.add_apply, hPv, hPv, hPv, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [Matrix.add_apply]; ring
      map_smul' := fun r X => by
        ext x; rw [RingHom.id_apply, ContinuousMap.smul_apply, hPv, hPv, Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [Matrix.smul_apply, Complex.real_smul]; ring }
  -- test functionals
  let ρ : Fin (2 * m) → Matrix (WI n) (WI n) ℂ →ₗ[ℝ] ℝ := fun j =>
    (if (j : ℕ) % 2 = 0 then Complex.reLm else Complex.imLm).comp ((κ ⟨(j : ℕ) / 2, by have := j.2; omega⟩).toLinearMap.comp PL)
  have hρb : ∀ j X, |ρ j X| ≤ Φ0 ^ 2 * Real.sqrt (∑ a, ∑ b, ‖X a b‖ ^ 2) := fun j X => by
    have h1 : ‖κ ⟨(j : ℕ) / 2, by have := j.2; omega⟩ (P X)‖ ≤ Φ0 ^ 2 * Real.sqrt (∑ a, ∑ b, ‖X a b‖ ^ 2) :=
      ((κ _).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hκ _)).trans (hPn X))
    by_cases hj : (j : ℕ) % 2 = 0
    · have : ρ j X = (κ ⟨(j : ℕ) / 2, by have := j.2; omega⟩ (P X)).re := by simp only [ρ, hj, if_true]; rfl
      rw [this]; exact (Complex.abs_re_le_norm _).trans h1
    · have : ρ j X = (κ ⟨(j : ℕ) / 2, by have := j.2; omega⟩ (P X)).im := by simp only [ρ, hj, if_false]; rfl
      rw [this]; exact (Complex.abs_im_le_norm _).trans h1
  have hMb : ∀ j a b, ‖Mrep (ρ j) a b‖ ≤ Φ0 ^ 2 := fun j a b => by
    have h1 := riesz_norm (ρ j) (B := Φ0 ^ 2) (by positivity) fun X _ => hρb j X
    have h2 : ‖Mrep (ρ j) a b‖ ^ 2 ≤ ∑ a, ∑ b, ‖Mrep (ρ j) a b‖ ^ 2 :=
      (Finset.single_le_sum (f := fun b => ‖Mrep (ρ j) a b‖ ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, ‖Mrep (ρ j) a b‖ ^ 2) (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ a))
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h2.trans h1)
  obtain ⟨J, qp, qm, Kp, Km, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := HM n hn m hm hmδ (fun j => Mrep (ρ j)) (fun j => Mrep_symm (ρ j)) hMb
  refine ⟨J, qp, qm, a1, a2, a3, a4, fun i => ?_, a11⟩
  have hsym : ∀ (q : S.KK) (K : XR F.R →L[ℂ] XR F.R), ‖q.1‖ ≤ min εp (1 / (2 * (F.CG + 1))) → MulBy K (fun z => (q.1 z).re) → (F.Xi n (TK (F.Gn n) K))ᵀ = F.Xi n (TK (F.Gn n) K) := by
    intro q K hq hK
    refine FM.TK_xi_symm hK.sym ?_
    have hKn : ‖K‖ ≤ 1 / (2 * (F.CG + 1)) := (mul_norm (norm_nonneg _) hK fun z => (Complex.abs_re_le_norm _).trans (q.1.norm_coe_le_norm z)).trans (hq.trans (min_le_right _ _))
    refine (comp_small (F.Gn_norm n) hKn hCG).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hW : ∀ (q : S.KK) (K : XR F.R →L[ℂ] XR F.R), ‖q.1‖ ≤ min εp (1 / (2 * (F.CG + 1))) → (∀ z ∉ ball (0 : E3) F.R, q.1 z = 0) → MulBy K (fun z => (q.1 z).re) →
      ‖S.WC q - P (F.Xi n (TK (F.Gn n) K))‖ ≤ Cp * (1 / 4) ^ n := by
    intro q K hq hq0 hK
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    have h1 := HP n q.1 K (hq.trans (min_le_left _ _)) q.2.2 hq0 hK x.1 x.1.2 x.2 x.2.2
    rw [ContinuousMap.sub_apply, hPv, ← FM.pt_eq]
    have e : S.WC q x = Wq F.k S.hDm S.hD q.1 (embC (x.1 : E3)) (embC (x.2 : E3)) := by rw [hg.hk]; rfl
    rw [e]; exact h1
  have hdat : ∀ (K : XR F.R →L[ℂ] XR F.R), (F.Xi n (TK (F.Gn n) K))ᵀ = F.Xi n (TK (F.Gn n) K) → ∀ j, F.Dat (fun j => Mrep (ρ j)) K j = ρ j (F.Xi n (TK (F.Gn n) K)) := by
    intro K hs j
    rw [riesz_sym (ρ j) hs, ← FM.LamM_tr]; rfl
  obtain ⟨Xp, hXp⟩ : ∃ Xp, Xp = F.Xi n (TK (F.Gn n) Kp) := ⟨_, rfl⟩
  obtain ⟨Xm, hXm⟩ : ∃ Xm, Xm = F.Xi n (TK (F.Gn n) Km) := ⟨_, rfl⟩
  have hj : ∀ j, |ρ j Xp - ρ j Xm| ≤ Real.exp (-n) := fun j => by
    have h1 := (PiLp.norm_apply_le (F.Dat (fun j => Mrep (ρ j)) Kp - F.Dat (fun j => Mrep (ρ j)) Km) j).trans a10
    rw [PiLp.sub_apply, hdat Kp (hsym qp Kp a5 a8) j, hdat Km (hsym qm Km a6 a9) j, ← hXp, ← hXm] at h1
    exact h1
  have h0' := hj ⟨2 * i, by have := i.2; omega⟩
  have h1' := hj ⟨2 * i + 1, by have := i.2; omega⟩
  have e0 : ∀ X, ρ ⟨2 * i, by have := i.2; omega⟩ X = (κ i (P X)).re := fun X => by
    have h2 : (2 * (i : ℕ)) % 2 = 0 := by omega
    have h3 : (⟨2 * (i : ℕ) / 2, by have := i.2; omega⟩ : Fin m) = i := Fin.ext (by simp)
    simp only [ρ, h2, if_true]
    change (κ ⟨2 * (i : ℕ) / 2, _⟩ (P X)).re = _
    rw [h3]
  have e1 : ∀ X, ρ ⟨2 * i + 1, by have := i.2; omega⟩ X = (κ i (P X)).im := fun X => by
    have h2 : ¬ (2 * (i : ℕ) + 1) % 2 = 0 := by omega
    have h3 : (⟨(2 * (i : ℕ) + 1) / 2, by have := i.2; omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
    simp only [ρ, h2, if_false]
    change (κ ⟨(2 * (i : ℕ) + 1) / 2, _⟩ (P X)).im = _
    rw [h3]
  rw [e0, e0, ← Complex.sub_re] at h0'
  rw [e1, e1, ← Complex.sub_im] at h1'
  have h2 : ‖κ i (P Xp) - κ i (P Xm)‖ ≤ 2 * Real.exp (-n) := (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have h3 : ∀ X Y, ‖κ i X - κ i Y‖ ≤ ‖X - Y‖ := fun X Y => by rw [← map_sub]; exact ((κ i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hκ i))
  have hp := (h3 _ _).trans (hW qp Kp a5 (fun z hz => (a7 z hz).1) a8)
  have hm' := (h3 _ _).trans (hW qm Km a6 (fun z hz => (a7 z hz).2) a9)
  rw [← hXp] at hp
  rw [← hXm] at hm'
  have h4 : (1 / 4 : ℝ) ^ n ≤ Real.exp (-n) := by
    have : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; apply inv_anti₀ (Real.exp_pos _); have := Real.exp_one_lt_d9; linarith
    calc (1 / 4 : ℝ) ^ n ≤ Real.exp (-1) ^ n := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h5 : κ i (S.WC qp) - κ i (S.WC qm) = (κ i (S.WC qp) - κ i (P Xp)) + (κ i (P Xp) - κ i (P Xm)) - (κ i (S.WC qm) - κ i (P Xm)) := by ring
  rw [h5]
  have h6 := norm_sub_le ((κ i (S.WC qp) - κ i (P Xp)) + (κ i (P Xp) - κ i (P Xm))) (κ i (S.WC qm) - κ i (P Xm))
  have h7 := norm_add_le (κ i (S.WC qp) - κ i (P Xp)) (κ i (P Xp) - κ i (P Xm))
  have h8 : Cp * (1 / 4) ^ n ≤ Cp * Real.exp (-n) := by gcongr
  linarith

/-- The vector of linear readings. -/
noncomputable def dLin {m : ℕ} (κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ) (q : S.KK) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i => κ i (S.WC q)

theorem risk_low {t : ℝ} (hts : t ≤ S.s) (ht : 0 ≤ t) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : S.KK → Y} {q1 q2 : S.KK} (h1 : q1 ∈ S.KP) (h2 : q2 ∈ S.KP) {x e : ℝ}
    (hA : ‖A q1 - A q2‖ ≤ 2 * e) (hx : 2 * x ≤ hsN t (fun y => q1.1 y - q2.1 y)) : ENNReal.ofReal x ≤ minimaxRisk (emb hts '' S.KP) (Function.extend (emb hts) A 0) e := by
  have hinj := emb_inj (S := S) hts ht
  refine le_trans ?_ (half_invMod_le_risk _ _ _)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  refine le_trans ?_ (le_invMod (mem_image_of_mem _ h1) (mem_image_of_mem _ h2) (by rw [hinj.extend_apply, hinj.extend_apply]; exact hA))
  have e2 : ∀ A : ℝ, ENNReal.ofReal A * 2 = ENNReal.ofReal (A * 2) := fun A => by rw [ENNReal.ofReal_mul' (by norm_num)]; norm_num
  rw [emb_sub, e2]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem vec_le {m : ℕ} {u : EuclideanSpace ℂ (Fin m)} {F : ℝ} (hF : 0 ≤ F) (h : ∀ i, ‖u i‖ ≤ F) : ‖u‖ ≤ Real.sqrt m * F := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc _ ≤ ∑ _i : Fin m, F ^ 2 := Finset.sum_le_sum fun i _ => by gcongr; exact h i
    _ = _ := by simp

set_option maxHeartbeats 1000000 in
/-- **Necessity**: for any reading map `A` with `‖A q₁ - A q₂‖ ≤ √m·max_i|κ_i(W₁-W₂)|`. -/
theorem rate_core (S : Setup) (h0 : (0 : E3) ∈ interior S.K) {σ : ℕ} (hσ : S.s = σ) (hM : 0 < S.M) {t : ℝ} (ht0 : 0 ≤ t) (hts : t < S.s) {A : ℝ} (hA : 0 < A) :
    ∃ (c L₀ : ℝ), 0 < c ∧ ∀ L ≥ L₀, ∀ (m : ℕ) (κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ), (∀ i, ‖κ i‖ ≤ 1) → ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (dat : S.KK → Y),
      (∀ q1 q2, ‖dat q1 - dat q2‖ ≤ ‖dLin κ q1 - dLin κ q2‖) →
      minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) dat 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t))) →
      c * L ^ 4 / Real.log L ^ 8 ≤ m := by
  obtain ⟨ct, C, hct, hC, H⟩ := main_lin S h0 hσ hM ht0 hts
  obtain ⟨p, hp⟩ : ∃ p, p = S.s - t := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; linarith
  rw [← hp] at H ⊢
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (4 * A / ct) ^ (-(1 / p)) / 3 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηp : (3 * η) ^ (-p) = 4 * A / ct := by
    rw [hη, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ← Real.rpow_mul (by positivity)]
    rw [show -(1 / p) * -p = 1 by field_simp, Real.rpow_one]
  obtain ⟨δ, n₀, hδ, H⟩ := H η hη0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ / 32 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  -- `(log L)^8 ≤ cL^4` for large `L`
  have hlog : ∃ L₁ : ℝ, ∀ L ≥ L₁, Real.log L ^ 8 ≤ c * L ^ 4 := by
    have h1 := (Real.isLittleO_pow_log_id_atTop (n := 8)).bound hc0
    obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp h1
    refine ⟨max L₁ 1, fun L hL => ?_⟩
    have h2 := hL₁ L ((le_max_left _ _).trans hL)
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    have hl := Real.log_nonneg hL1
    simp only [id] at h2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)] at h2
    refine h2.trans ?_
    have : L ≤ L ^ 4 := le_self_pow₀ hL1 (by norm_num)
    gcongr
  obtain ⟨L₁, hL₁⟩ := hlog
  refine ⟨c, max (max L₁ 3) (max n₀ (Real.log (C + 1))), hc0, fun L hL m κ hκ Y _ _ dat hdat hr => ?_⟩
  have l1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l2 : 3 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have l3 : (n₀ : ℝ) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have l4 : Real.log (C + 1) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < L := by linarith
  have hlL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; have := Real.exp_one_lt_d9; linarith
  have hlL0 : 0 < Real.log L ^ 8 := by positivity
  by_contra hcon
  push_neg at hcon
  rw [lt_div_iff₀ hlL0] at hcon
  -- use `m' = m+1` readings
  obtain ⟨κ', hκ'⟩ : ∃ κ' : Fin (m + 1) → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ, κ' = fun i : Fin (m + 1) => if h : (i : ℕ) < m then κ ⟨i, h⟩ else 0 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈2 * L⌉₊ := ⟨_, rfl⟩
  have hnl : 2 * L ≤ n := by rw [hn]; exact Nat.le_ceil _
  have hnu : (n : ℝ) ≤ 3 * L := by rw [hn]; have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * L); linarith
  have hnn : n₀ ≤ n := by have : (n₀ : ℝ) ≤ n := by linarith
                          exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : Real.log n ≤ 2 * Real.log L := by
    calc Real.log n ≤ Real.log (L ^ 2) := Real.log_le_log hn0 (by nlinarith)
      _ = _ := by rw [Real.log_pow]; push_cast; ring
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hcond : ((m + 1 : ℕ) : ℝ) * Real.log n ^ 8 ≤ δ * (n : ℝ) ^ 4 := by
    have b1 := hL₁ L l1
    calc ((m + 1 : ℕ) : ℝ) * Real.log n ^ 8 ≤ ((m : ℝ) + 1) * (2 * Real.log L) ^ 8 := by push_cast; gcongr
      _ = 256 * (m * Real.log L ^ 8 + Real.log L ^ 8) := by ring
      _ ≤ 256 * (c * L ^ 4 + c * L ^ 4) := by gcongr
      _ = δ * (2 * L) ^ 4 := by rw [hc]; ring
      _ ≤ δ * (n : ℝ) ^ 4 := by gcongr
  obtain ⟨J, qp, qm, a1, a2, a3, a4, a5, a6⟩ := H n hnn (m + 1) (by omega) hcond κ' (fun i => by
    rw [hκ']; dsimp only
    by_cases h : (i : ℕ) < m
    · rw [dif_pos h]; exact hκ _
    · rw [dif_neg h, norm_zero]; exact zero_le_one)
  have hexp : C * Real.exp (-n) ≤ 2 * Real.exp (-L) := by
    have b1 : C + 1 ≤ Real.exp L := by rwa [← Real.log_le_iff_le_exp (by linarith)]
    have b2 : Real.exp (-(n : ℝ)) ≤ Real.exp (-L) * Real.exp (-L) := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have b3 := Real.exp_pos (-L)
    calc C * Real.exp (-n) ≤ Real.exp L * (Real.exp (-L) * Real.exp (-L)) := by gcongr; linarith
      _ = Real.exp (-L) := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := by linarith
  have hd : ‖dat qp - dat qm‖ ≤ 2 * (Real.sqrt m * Real.exp (-L)) := by
    refine (hdat qp qm).trans ?_
    have b1 := vec_le (u := dLin κ qp - dLin κ qm) (F := 2 * Real.exp (-L)) (by positivity) fun i => by
      have h1 := a5 ⟨i, by have := i.2; omega⟩
      have h2 : κ' ⟨i, by have := i.2; omega⟩ = κ i := by rw [hκ']; dsimp only; rw [dif_pos i.2]
      rw [h2] at h1
      exact h1.trans hexp
    refine b1.trans (le_of_eq (by ring))
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast a1
  have hJL : (J : ℝ) ≤ 3 * η * L := by
    calc (J : ℝ) ≤ η * n := a2
      _ ≤ η * (3 * L) := by gcongr
      _ = _ := by ring
  have hsep : 2 * (2 * A * L ^ (-p)) ≤ hsN t (fun x => qp.1 x - qm.1 x) := by
    refine le_trans ?_ a6
    have b1 : (3 * η * L) ^ (-p) ≤ (J : ℝ) ^ (-p) := Real.rpow_le_rpow_of_nonpos hJ0 hJL (by linarith)
    rw [Real.mul_rpow (by positivity) hL0.le, hηp] at b1
    calc 2 * (2 * A * L ^ (-p)) = ct * (4 * A / ct * L ^ (-p)) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hlow := (risk_low (S := S) hts.le ht0 a3 a4 hd hsep).trans hr
  have hpos : 0 < A * L ^ (-p) := by positivity
  rw [ENNReal.ofReal_le_ofReal_iff hpos.le] at hlow
  linarith

/-- Evaluation at a pair of points. -/
noncomputable def evR (z : S.Γ × S.Γ) : C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous { toFun := fun f => f z, map_add' := fun f g => rfl, map_smul' := fun c f => rfl } 1 fun f => by rw [one_mul]; exact f.norm_coe_le_norm z

theorem evR_norm (z : S.Γ × S.Γ) : ‖evR z‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- An `m`-point design `Z ⊂ U` attains the error level `AL^{-(s-t)}` (for either of the two observations). -/
def GoodM (S : Setup) (U : Set (S.Γ × S.Γ)) {t : ℝ} (hts : t < S.s) (A L : ℝ) (m : ℕ) : Prop := ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ i, z i ∈ U) ∧
  minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t)))
def GoodC (S : Setup) (U : Set (S.Γ × S.Γ)) {t : ℝ} (hts : t < S.s) (A L : ℝ) (m : ℕ) : Prop := ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ i, z i ∈ U) ∧
  minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t)))

/-- `m_A(L)`, the least number of points (0 by convention if no design exists; designs are shown below to exist
for large `L`). -/
noncomputable def mA (P : ℕ → Prop) : ℕ := sInf {m | P m}

variable {σΓ : Measure S.Γ}

/-- **th:rate**. -/
theorem th_rate (X : S.ExtR) (hσΓ : SurfDens σΓ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U) (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σΓ.prod σΓ) U)
    (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    -- necessity: any list of pairs (repetitions allowed), both observations
    (∀ A : ℝ, 0 < A → ∃ c L₀ : ℝ, 0 < c ∧ ∀ L ≥ L₀, ∀ (m : ℕ) (z : Fin m → S.Γ × S.Γ),
      (minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t))) → c * L ^ 4 / Real.log L ^ 8 ≤ m) ∧
      (minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t))) → c * L ^ 4 / Real.log L ^ 8 ≤ m)) ∧
    -- sufficiency: one design for both observations
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧ (∀ L ≥ (1 : ℝ), ∃ m : ℕ, (m : ℝ) ≤ C * L ^ 4 ∧ ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ i, z i ∈ U) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A₀ * L ^ (-(S.s - t))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A₀ * L ^ (-(S.s - t)))) ∧
      ∀ A ≥ A₀, Tendsto (fun L : ℝ => Real.log (mA (GoodM S U hts A L)) / Real.log L) atTop (𝓝 4) ∧ Tendsto (fun L : ℝ => Real.log (mA (GoodC S U hts A L)) / Real.log L) atTop (𝓝 4) := by
  have hnec : ∀ A : ℝ, 0 < A → ∃ c L₀ : ℝ, 0 < c ∧ ∀ L ≥ L₀, ∀ (m : ℕ) (z : Fin m → S.Γ × S.Γ),
      (minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t))) → c * L ^ 4 / Real.log L ^ 8 ≤ m) ∧
      (minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t))) → c * L ^ 4 / Real.log L ^ 8 ≤ m) := by
    intro A hA
    obtain ⟨c, L₀, hc, H⟩ := rate_core S h0 hn hM ht hts hA
    refine ⟨c, L₀, hc, fun L hL m z => ?_⟩
    have e : ∀ q : S.KK, dLin (fun i => evR (z i)) q = dCZ z q := fun q => rfl
    refine ⟨fun h => H L hL m (fun i => evR (z i)) (fun i => evR_norm _) (dMZ z) (fun q1 q2 => ?_) h, fun h => H L hL m (fun i => evR (z i)) (fun i => evR_norm _) (dCZ z) (fun q1 q2 => ?_) h⟩
    · rw [e, e]; exact dM_le_dC z q1 q2
    · rw [e, e]
  have hne : S.KP.Nonempty := by
    obtain ⟨qp, _, h1, _⟩ := examples_KP h0 hn hM
    exact ⟨qp 0, (h1 0).1⟩
  obtain ⟨C0, hC0, HU⟩ := smp_upper X hσΓ hU hUX hUpos hne ht hts
  obtain ⟨p, hp⟩ : ∃ p, p = S.s - t := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; linarith
  have hsuf : ∀ L ≥ (1 : ℝ), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ 16 * L ^ 4 ∧ ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ i, z i ∈ U) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (C0 * L ^ (-(S.s - t))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (C0 * L ^ (-(S.s - t))) := by
    intro L hL
    have hL0 : 0 < L := by linarith
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈L⌉₊ := ⟨_, rfl⟩
    have hNl : L ≤ N := by rw [hN]; exact Nat.le_ceil L
    have hNu : (N : ℝ) ≤ 2 * L := by rw [hN]; have := Nat.ceil_lt_add_one hL0.le; linarith
    have hN0 : (0 : ℝ) < N := by linarith
    have hN1 : 1 ≤ N := by have : (0 : ℝ) < N := hN0
                           exact_mod_cast this
    obtain ⟨z, z1, z2, z3⟩ := HU (N ^ 4) (Nat.one_le_pow _ _ hN1)
    have h1 := z3 (Real.exp (-L)) (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
    have e1 : Real.log (1 / Real.exp (-L)) = L := by rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
    have e2 : max (((N ^ 4 : ℕ) : ℝ) ^ (-(S.s - t) / 4)) (Real.log (1 / Real.exp (-L)) ^ (-(S.s - t))) ≤ L ^ (-(S.s - t)) := by
      rw [e1, ← hp]
      refine max_le ?_ le_rfl
      have e3 : ((N ^ 4 : ℕ) : ℝ) ^ (-p / 4) = (N : ℝ) ^ (-p) := by
        push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
      rw [e3]; exact Real.rpow_le_rpow_of_nonpos hL0 hNl (by linarith)
    have e4 : ENNReal.ofReal (C0 * max (((N ^ 4 : ℕ) : ℝ) ^ (-(S.s - t) / 4)) (Real.log (1 / Real.exp (-L)) ^ (-(S.s - t)))) ≤ ENNReal.ofReal (C0 * L ^ (-(S.s - t))) :=
      ENNReal.ofReal_le_ofReal (by gcongr)
    refine ⟨N ^ 4, Nat.one_le_pow _ _ hN1, ?_, z, z1, z2, h1.1.trans e4, h1.2.trans e4⟩
    push_cast
    calc (N : ℝ) ^ 4 ≤ (2 * L) ^ 4 := by gcongr
      _ = _ := by ring
  refine ⟨hnec, C0, 16, hC0, by norm_num, fun L hL => ?_, fun A hA => ?_⟩
  · obtain ⟨m, -, h1, h2⟩ := hsuf L hL; exact ⟨m, h1, h2⟩
  · obtain ⟨c, L₀, hc, H⟩ := hnec A (hC0.trans_le hA)
    have mono : ∀ L : ℝ, 1 ≤ L → ENNReal.ofReal (C0 * L ^ (-(S.s - t))) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t))) := fun L hL => ENNReal.ofReal_le_ofReal (by gcongr)
    have key : ∀ P : ℝ → ℕ → Prop, (∀ L ≥ (1 : ℝ), ∃ m : ℕ, (m : ℝ) ≤ 16 * L ^ 4 ∧ P L m) → (∀ L ≥ L₀, ∀ m, P L m → c * L ^ 4 / Real.log L ^ 8 ≤ m) →
        Tendsto (fun L : ℝ => Real.log (mA (P L)) / Real.log L) atTop (𝓝 4) := by
      intro P h1 h2
      refine log_ratio_four (m := fun L => (mA (P L) : ℝ)) hc (by norm_num : (0 : ℝ) < 16) ?_ ?_
      · filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop (1 : ℝ)] with L hL hL1
        obtain ⟨m, -, hm⟩ := h1 L hL1
        exact h2 L hL _ (Nat.sInf_mem (s := {m | P L m}) ⟨m, hm⟩)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL1
        obtain ⟨m, hm1, hm⟩ := h1 L hL1
        have : mA (P L) ≤ m := Nat.sInf_le (s := {m | P L m}) hm
        exact (by exact_mod_cast this : (mA (P L) : ℝ) ≤ m).trans hm1
    refine ⟨key (fun L m => GoodM S U hts A L m) (fun L hL => ?_) (fun L hL m h => ?_), key (fun L m => GoodC S U hts A L m) (fun L hL => ?_) (fun L hL m h => ?_)⟩
    · obtain ⟨m, -, h1, z, z1, z2, z3, -⟩ := hsuf L hL; exact ⟨m, h1, z, z1, z2, z3.trans (mono L hL)⟩
    · obtain ⟨z, -, -, h3⟩ := h; exact (H L hL m z).1 h3
    · obtain ⟨m, -, h1, z, z1, z2, -, z3⟩ := hsuf L hL; exact ⟨m, h1, z, z1, z2, z3.trans (mono L hL)⟩
    · obtain ⟨z, -, -, h3⟩ := h; exact (H L hL m z).2 h3

/-- **cor:preset**. -/
theorem cor_preset (X : S.ExtR) (hσΓ : SurfDens σΓ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U) (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σΓ.prod σΓ) U)
    (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    (∀ A : ℝ, 0 < A → ∃ c L₀ : ℝ, 0 < c ∧ ∀ L ≥ L₀, ∀ (m : ℕ) (κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ), (∀ i, ‖κ i‖ ≤ 1) →
      minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dLin κ) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A * L ^ (-(S.s - t))) → c * L ^ 4 / Real.log L ^ 8 ≤ m) ∧
    ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 < C ∧ ∀ L ≥ (1 : ℝ), ∃ (m : ℕ) (κ : Fin m → C(S.Γ × S.Γ, ℂ) →L[ℝ] ℂ), (m : ℝ) ≤ C * L ^ 4 ∧ (∀ i, ‖κ i‖ ≤ 1) ∧
      minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dLin κ) 0) (Real.sqrt m * Real.exp (-L)) ≤ ENNReal.ofReal (A₀ * L ^ (-(S.s - t))) := by
  refine ⟨fun A hA => ?_, ?_⟩
  · obtain ⟨c, L₀, hc, H⟩ := rate_core S h0 hn hM ht hts hA
    exact ⟨c, L₀, hc, fun L hL m κ hκ h => H L hL m κ hκ (dLin κ) (fun _ _ => le_rfl) h⟩
  · obtain ⟨-, A₀, C, hA₀, hC, H, -⟩ := th_rate X hσΓ hU hUX hUpos h0 hn hM ht hts
    refine ⟨A₀, C, hA₀, hC, fun L hL => ?_⟩
    obtain ⟨m, h1, z, -, -, -, h2⟩ := H L hL
    exact ⟨m, fun i => evR (z i), h1, fun i => evR_norm _, h2⟩

end Setup
end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.main_lin
#print axioms PaperVerify.IM8.Setup.rate_core
#print axioms PaperVerify.IM8.Setup.th_rate
#print axioms PaperVerify.IM8.Setup.cor_preset
