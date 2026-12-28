import PaperVerify.IM8BnStabM
import PaperVerify.IM8BnSample
import PaperVerify.IM8MinimaxFull
import PaperVerify.IM8SmpUpper

/-!
# The linearized data maps `Ċ_U`, `Ṁ_U` and the sampling maps

* `Wd_sub`: `Ẇ` is linear in the potential;
* `Wd_bW`, `Mfun_bM`: agreement with `bW`, `bM` of `IM8BnRank` (endpoints on `Γ`);
* `bwZ`, `bmZ`: sampling at `m` points (`EuclideanSpace`, noise `‖e‖₂ ≤ √m ε`, i.e. `‖e‖_m ≤ ε`);
* `bwU`, `bmU`: `L²(U)` data; the norm of a difference is `delW`, `delM`.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction

namespace PaperVerify.IM8

namespace Setup
variable (S : Setup)

theorem Qmul_sub (p1 p2 : E3 →ᵇ ℂ) : Qmul S.D (p1 - p2) = Qmul S.D p1 - Qmul S.D p2 := by
  ext1 u
  refine Lp.ext ?_
  rw [ContinuousLinearMap.sub_apply]
  filter_upwards [mulOp_ae (volume.restrict S.D) (p1 - p2).continuous.stronglyMeasurable
      (fun x => (p1 - p2).norm_coe_le_norm x) u,
    mulOp_ae (volume.restrict S.D) p1.continuous.stronglyMeasurable (fun x => p1.norm_coe_le_norm x) u,
    mulOp_ae (volume.restrict S.D) p2.continuous.stronglyMeasurable (fun x => p2.norm_coe_le_norm x) u,
    Lp.coeFn_sub (Qmul S.D p1 u) (Qmul S.D p2 u)] with x h1 h2 h3 h4
  have h1' : (Qmul S.D (p1 - p2) u : E3 → ℂ) x = (p1 - p2) x * u x := h1
  have h2' : (Qmul S.D p1 u : E3 → ℂ) x = p1 x * u x := h2
  have h3' : (Qmul S.D p2 u : E3 → ℂ) x = p2 x * u x := h3
  rw [h1', h4, Pi.sub_apply, h2', h3', BoundedContinuousFunction.sub_apply]; ring

theorem Wd_sub (p1 p2 : E3 →ᵇ ℂ) (x y : Fin 3 → ℂ) : S.Wd (p1 - p2) x y = S.Wd p1 x y - S.Wd p2 x y := by
  unfold Wd
  rw [S.Qmul_sub, ContinuousLinearMap.sub_apply, map_sub]

/-- Agreement with `bW`. -/
theorem Wd_bW (q1 q2 : S.KK) {x y : E3} (hx : x ∈ S.Γ) (hy : y ∈ S.Γ) :
    S.bW (fun z => (q1.1 z - q2.1 z).re) x y = S.Wd (q1.1 - q2.1) (embC x) (embC y) := by
  obtain ⟨d0, hd0, hsep⟩ := S.sep
  rw [S.Wd_real _ hd0 (hsep x hx) (hsep y hy)]
  have hpK : ∀ z, z ∉ S.K → (q1.1 - q2.1) z = 0 := fun z hz => by
    rw [BoundedContinuousFunction.sub_apply, q1.2.1.1 z hz, q2.2.1.1 z hz, sub_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero S.hDm S.hKD fun z hz => by
    rw [hpK z hz.2, zero_mul, mul_zero]]
  unfold bW μK
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hre : (((q1.1 z - q2.1 z).re : ℝ) : ℂ) = (q1.1 - q2.1) z := by
    rw [BoundedContinuousFunction.sub_apply]
    refine Complex.ext (by simp) ?_
    simp [q1.2.2 z, q2.2.2 z]
  show Phic S.k (embC x) (embC z) * (((q1.1 z - q2.1 z).re : ℝ) : ℂ) * Phic S.k (embC z) (embC y) = _
  rw [hre, Phic_embC, Phic_embC]; ring

theorem Mfun_bM (q1 q2 : S.KK) {x y : E3} (hx : x ∈ S.Γ) (hy : y ∈ S.Γ) :
    S.bM (fun z => (q1.1 z - q2.1 z).re) x y = S.Mfun q1 q2 (⟨x, hx⟩, ⟨y, hy⟩) := by
  unfold bM Mfun
  rw [S.Wd_bW q1 q2 hx hy]

/-- The integral of `|v| = |q₁−q₂|` over `K` is bounded. -/
theorem int_bd : ∃ I : ℝ, 0 ≤ I ∧ ∀ q1 q2 : S.KK,
    Integrable (fun z => (q1.1 z - q2.1 z).re) S.μK ∧ ∫ z, |(q1.1 z - q2.1 z).re| ∂S.μK ≤ I := by
  obtain ⟨M, hM, hMb⟩ := S.KK_bdd
  refine ⟨2 * M * (S.μK univ).toReal, by positivity, fun q1 q2 => ?_⟩
  have hb : ∀ z, |(q1.1 z - q2.1 z).re| ≤ 2 * M := fun z => by
    refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    linarith [(q1.1.norm_coe_le_norm z).trans (hMb q1), (q2.1.norm_coe_le_norm z).trans (hMb q2)]
  have hc : Continuous fun z => (q1.1 z - q2.1 z).re :=
    Complex.continuous_re.comp (q1.1.continuous.sub q2.1.continuous)
  have hi : Integrable (fun z => (q1.1 z - q2.1 z).re) S.μK :=
    Integrable.of_bound hc.aestronglyMeasurable (2 * M) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hb z)
  refine ⟨hi, ?_⟩
  calc ∫ z, |(q1.1 z - q2.1 z).re| ∂S.μK ≤ ∫ _z, 2 * M ∂S.μK :=
        integral_mono hi.abs (integrable_const _) hb
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]; rfl

/-! ## Data maps -/

/-- `Ṁ[q]` (a single potential). -/
noncomputable def MdΓ (q : S.KK) (x : S.Γ × S.Γ) : ℝ :=
  (Complex.exp (-(Complex.I * S.k * (‖(x.1 : E3) - x.2‖ : ℂ))) * S.Wd q.1 (embC x.1) (embC x.2)).re

theorem MdΓ_sub (q1 q2 : S.KK) (x : S.Γ × S.Γ) : S.MdΓ q1 x - S.MdΓ q2 x = S.Mfun q1 q2 x := by
  unfold MdΓ Mfun
  rw [S.Wd_sub, mul_sub, Complex.sub_re]

theorem Wd_lip : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (p : E3 →ᵇ ℂ) (x : S.Γ × S.Γ),
    ‖S.Wd p (embC x.1) (embC x.2)‖ ≤ Λ * ‖p‖ := by
  obtain ⟨η, hη, Λ, hΛ, h⟩ := S.ana_d
  exact ⟨Λ, hΛ, fun p x => (h p).2 (embC x.1, embC x.2) ⟨S.mem_E hη x.1.2, S.mem_E hη x.2.2⟩⟩

theorem Wd_eval_cont (x : S.Γ × S.Γ) : Continuous fun q : S.KK => S.Wd q.1 (embC x.1) (embC x.2) := by
  obtain ⟨Λ, hΛ, h⟩ := S.Wd_lip
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Λ, hΛ⟩) fun q q' => ?_).continuous
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, ← S.Wd_sub]
  exact h _ x

theorem MdΓ_eval_cont (x : S.Γ × S.Γ) : Continuous fun q : S.KK => S.MdΓ q x :=
  Complex.continuous_re.comp (continuous_const.mul (S.Wd_eval_cont x))

variable {S}

/-- Complex sampling `Ċ_Z`. -/
noncomputable def bwZ {m : ℕ} (z : Fin m → S.Γ × S.Γ) (q : S.KK) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 fun i => S.Wd q.1 (embC (z i).1) (embC (z i).2)
/-- Modulus sampling `Ṁ_Z`. -/
noncomputable def bmZ {m : ℕ} (z : Fin m → S.Γ × S.Γ) (q : S.KK) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => S.MdΓ q (z i)

theorem bwZ_cont {m : ℕ} (z : Fin m → S.Γ × S.Γ) : Continuous (bwZ (S := S) z) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => S.Wd_eval_cont (z i))

theorem bmZ_cont {m : ℕ} (z : Fin m → S.Γ × S.Γ) : Continuous (bmZ (S := S) z) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => S.MdΓ_eval_cont (z i))

theorem bwZ_sq {m : ℕ} (z : Fin m → S.Γ × S.Γ) (q1 q2 : S.KK) :
    ‖bwZ z q1 - bwZ z q2‖ ^ 2 = ∑ i, ‖S.Wd (q1.1 - q2.1) (embC (z i).1) (embC (z i).2)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ‖S.Wd q1.1 _ _ - S.Wd q2.1 _ _‖ ^ 2 = _
  rw [S.Wd_sub]

theorem bmZ_sq {m : ℕ} (z : Fin m → S.Γ × S.Γ) (q1 q2 : S.KK) :
    ‖bmZ z q1 - bmZ z q2‖ ^ 2 = ∑ i, S.Mfun q1 q2 (z i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  show (S.MdΓ q1 (z i) - S.MdΓ q2 (z i)) ^ 2 = _
  rw [MdΓ_sub]

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.Wd_bW
#print axioms PaperVerify.IM8.Setup.bmZ_sq
