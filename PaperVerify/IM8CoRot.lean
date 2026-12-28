import PaperVerify.IM8StBase
import PaperVerify.IM8ExamplesLow
import PaperVerify.IM8Core

/-!
# The core path and (odd)

`q` real, `q∘O = -q` (`O` the rotation by `π/J` about the axis), `M` multiplication by `q`;
`T_p = p(I-Vp)^{-1}`, `Ḋ = T_q - T_{-q}`.
* `Uo O`: `f ↦ f∘O` commutes with `V` and anticommutes with `M`, hence anticommutes with `Ḋ` (`Dd_anti`);
* `Az J m`: the span of the eigenvectors of `Uo` with eigenvalues `e^{iπj/J}` (`|j| ≤ m`);
* **`odd_zero`**: `f, g ∈ Az J m`, `2m < J` ⇒ `(f, Ḋg) = 0`.
Difference from the paper: (odd) is proved not with the odd and even terms of the Neumann series but with the
symmetry under rotation by `π/J` (`cos(Jφ + π) = -cos(Jφ)`).
* The path `K_c(t) = D(t)(I+VD(t))^{-1}`: symmetric, real, supported in the core; norm, endpoints, derivative.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8

theorem iso_mp (O : E3 ≃ₗᵢ[ℝ] E3) (D : ℝ) : MeasurePreserving O (muR D) (muR D) := by
  have h := O.measurePreserving.restrict_preimage (s := ball (0 : E3) D) measurableSet_ball
  have e : O ⁻¹' ball (0 : E3) D = ball 0 D := by ext x; simp [mem_ball_zero_iff, O.norm_map]
  rwa [e] at h

/-- `f ↦ f∘O`. -/
noncomputable def Uo (O : E3 ≃ₗᵢ[ℝ] E3) (D : ℝ) : XR D →L[ℂ] XR D := (Lp.compMeasurePreservingₗᵢ ℂ O (iso_mp O D)).toContinuousLinearMap

theorem Uo_ae (O : E3 ≃ₗᵢ[ℝ] E3) {D : ℝ} (f : XR D) : (Uo O D f : E3 → ℂ) =ᵐ[muR D] fun x => (f : E3 → ℂ) (O x) := Lp.coeFn_compMeasurePreserving f (iso_mp O D)

theorem ae_iso (O : E3 ≃ₗᵢ[ℝ] E3) {D : ℝ} {p : E3 → Prop} (hp : ∀ᵐ x ∂(muR D), p x) : ∀ᵐ x ∂(muR D), p (O x) := (iso_mp O D).quasiMeasurePreserving.ae hp

theorem Uo_pair (O : E3 ≃ₗᵢ[ℝ] E3) {D : ℝ} (f g : XR D) : pair (muR D) (Uo O D f) (Uo O D g) = pair (muR D) f g := by
  rw [pair_apply, pair_apply]
  have hc := (iso_mp O D).integral_comp O.toHomeomorph.measurableEmbedding (fun y => (f : E3 → ℂ) y * (g : E3 → ℂ) y)
  rw [← hc]
  refine integral_congr_ae ?_
  filter_upwards [Uo_ae O f, Uo_ae O g] with x h1 h2
  rw [h1, h2]

set_option maxHeartbeats 4000000 in
theorem Uo_V (O : E3 ≃ₗᵢ[ℝ] E3) (k D : ℝ) (f : XR D) : Uo O D (Vre k D f) = Vre k D (Uo O D f) := by
  apply Lp.ext
  filter_upwards [Uo_ae O (Vre k D f), ae_iso O (Vre_ae k D f), Vre_ae k D (Uo O D f)] with x h1 h2 h3
  have hz : Uo O D (Vz k D (O x)) = Vz k D x := by
    apply Lp.ext
    filter_upwards [Uo_ae O (Vz k D (O x)), ae_iso O (Vz_ae k D (O x)), Vz_ae k D x] with w a1 a2 a3
    rw [a1, a2, a3]
    have : ‖O x - O w‖ = ‖x - w‖ := by rw [← map_sub, O.norm_map]
    simp only [Kre, PhiK, this]
  rw [h1, h2, h3, ← Uo_pair O (Vz k D (O x)) f, hz]

/-- Multiplication by `q`. -/
def MulBy {D : ℝ} (T : XR D →L[ℂ] XR D) (q : E3 → ℝ) : Prop := ∀ f, (T f : E3 → ℂ) =ᵐ[muR D] fun x => (q x : ℂ) * (f : E3 → ℂ) x

theorem MulBy.uniq {D : ℝ} {T T' : XR D →L[ℂ] XR D} {q : E3 → ℝ} (h : MulBy T q) (h' : MulBy T' q) : T = T' := by
  ext1 f; apply Lp.ext
  filter_upwards [h f, h' f] with x a b
  rw [a, b]

theorem MulBy.neg {D : ℝ} {T : XR D →L[ℂ] XR D} {q : E3 → ℝ} (h : MulBy T q) : MulBy (-T) fun x => -q x := fun f => by
  filter_upwards [h f, Lp.coeFn_neg (T f)] with x a b
  have e : ((-T) f : XR D) = -(T f) := rfl
  rw [e, b, Pi.neg_apply, a]; push_cast; ring

theorem MulBy.sym {D : ℝ} {T : XR D →L[ℂ] XR D} {q : E3 → ℝ} (h : MulBy T q) (f g : XR D) : pair (muR D) (T f) g = pair (muR D) f (T g) := by
  rw [pair_apply, pair_apply]
  refine integral_congr_ae ?_
  filter_upwards [h f, h g] with x h1 h2
  rw [h1, h2]; ring

theorem MulBy.real {D : ℝ} {T : XR D →L[ℂ] XR D} {q : E3 → ℝ} (h : MulBy T q) (f : XR D) : T (star f) = star (T f) := by
  apply Lp.ext
  filter_upwards [h (star f), star_ae (T f), h f, star_ae f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_mul, Complex.conj_ofReal]

theorem MulBy.sup {D b : ℝ} {T : XR D →L[ℂ] XR D} {q : E3 → ℝ} (h : MulBy T q) (hq : ∀ x ∉ ball (0 : E3) b, q x = 0) (f : XR D) : SupB b D (T f) := by
  filter_upwards [h f] with x h1 hx
  rw [h1, hq x hx, Complex.ofReal_zero, zero_mul]

theorem Uo_mul (O : E3 ≃ₗᵢ[ℝ] E3) {D : ℝ} {T : XR D →L[ℂ] XR D} {q : E3 → ℝ} (h : MulBy T q) (hq : ∀ x, q (O x) = -q x) (f : XR D) : Uo O D (T f) = -(T (Uo O D f)) := by
  apply Lp.ext
  filter_upwards [Uo_ae O (T f), ae_iso O (h f), h (Uo O D f), Uo_ae O f, Lp.coeFn_neg (T (Uo O D f))] with x a1 a2 a3 a4 a5
  rw [a1, a2, a5, Pi.neg_apply, a3, a4, hq]; push_cast; ring

/-! ### The path -/
section path
variable {D : ℝ} (V M : XR D →L[ℂ] XR D)

/-- `T_p = p(I-Vp)^{-1}`. -/
noncomputable def Tp : XR D →L[ℂ] XR D := M.comp (ivO (V.comp M))
noncomputable def Dt (t : ℝ) : XR D →L[ℂ] XR D := (1 - t) • Tp V (-M) + t • Tp V M
/-- `K_c(t) = D(t)(I+VD(t))^{-1}`. -/
noncomputable def Kct (t : ℝ) : XR D →L[ℂ] XR D := (Dt V M t).comp (ivO (-(V.comp (Dt V M t))))
/-- `Ḋ = T_q - T_{-q}`. -/
noncomputable def Ddt : XR D →L[ℂ] XR D := Tp V M - Tp V (-M)
/-- `K̇_c = (I+DV)^{-1}Ḋ(I+VD)^{-1}`. -/
noncomputable def Kcd (t : ℝ) : XR D →L[ℂ] XR D := (ivO (-((Dt V M t).comp V))).comp ((Ddt V M).comp (ivO (-(V.comp (Dt V M t)))))

variable {V M}

theorem comp_small {A B : XR D →L[ℂ] XR D} {a b : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (ha : 0 ≤ a) : ‖A.comp B‖ ≤ a * b :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA hB (norm_nonneg _) ha)

theorem sym_res {G K : XR D →L[ℂ] XR D} (hG : ∀ f g, pair (muR D) (G f) g = pair (muR D) f (G g)) (hK : ∀ f g, pair (muR D) (K f) g = pair (muR D) f (K g))
    (h : ‖G.comp K‖ ≤ 1 / 2) (f g : XR D) : pair (muR D) (K (ivO (G.comp K) f)) g = pair (muR D) f (K (ivO (G.comp K) g)) := by
  have hS := (ivO_spec h).1
  conv_lhs => rw [← hS g]
  conv_rhs => rw [← hS f]
  simp only [ContinuousLinearMap.comp_apply]
  rw [map_sub, map_sub, ContinuousLinearMap.sub_apply, ← hG, hK]

theorem real_res {G K : XR D →L[ℂ] XR D} (hG : ∀ f, G (star f) = star (G f)) (hK : ∀ f, K (star f) = star (K f)) (h : ‖G.comp K‖ ≤ 1 / 2) (f : XR D) :
    ivO (G.comp K) (star f) = star (ivO (G.comp K) f) := by
  symm
  refine ivO_uniq h ?_
  have h1 := (ivO_spec h).1 f
  rw [sub_eq_iff_eq_add] at h1
  conv_lhs => rw [h1]
  rw [lstar_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hK, hG]

theorem Tp_norm {v e : ℝ} (hV : ‖V‖ ≤ v) (hM : ‖M‖ ≤ e) (h : v * e ≤ 1 / 8) (hv : 0 ≤ v) : ‖V.comp M‖ ≤ 1 / 2 ∧ ‖Tp V M‖ ≤ 2 * e := by
  have he : 0 ≤ e := (norm_nonneg _).trans hM
  have h1 : ‖V.comp M‖ ≤ 1 / 2 := (comp_small hV hM hv).trans (by linarith)
  refine ⟨h1, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_⟩
  calc _ ≤ ‖M‖ * ‖ivO (V.comp M) f‖ := M.le_opNorm _
    _ ≤ e * (2 * ‖f‖) := by have := (ivO_spec h1).2.2 f; gcongr
    _ = _ := by ring

theorem Dt_norm {v e t : ℝ} (hV : ‖V‖ ≤ v) (hM : ‖M‖ ≤ e) (h : v * e ≤ 1 / 8) (hv : 0 ≤ v) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖Dt V M t‖ ≤ 2 * e ∧ ‖V.comp (Dt V M t)‖ ≤ 1 / 4 ∧
    ‖(Dt V M t).comp V‖ ≤ 1 / 4 := by
  have he : 0 ≤ e := (norm_nonneg _).trans hM
  have a1 := (Tp_norm hV hM h hv).2
  have a2 := (Tp_norm (M := -M) hV (by rw [norm_neg]; exact hM) h hv).2
  have a3 : ‖Dt V M t‖ ≤ 2 * e := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t), Real.norm_of_nonneg h0]
    calc _ ≤ (1 - t) * (2 * e) + t * (2 * e) := by gcongr <;> linarith
      _ = _ := by ring
  exact ⟨a3, (comp_small hV a3 hv).trans (by linarith), (comp_small a3 hV (by positivity)).trans (by linarith)⟩

theorem Kct_norm {v e t : ℝ} (hV : ‖V‖ ≤ v) (hM : ‖M‖ ≤ e) (h : v * e ≤ 1 / 8) (hv : 0 ≤ v) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖Kct V M t‖ ≤ 4 * e := by
  obtain ⟨a1, a2, -⟩ := Dt_norm hV hM h hv h0 h1
  have he : 0 ≤ e := (norm_nonneg _).trans hM
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  calc _ ≤ ‖Dt V M t‖ * ‖ivO (-(V.comp (Dt V M t))) f‖ := (Dt V M t).le_opNorm _
    _ ≤ (2 * e) * (2 * ‖f‖) := by have := (ivO_spec (A := -(V.comp (Dt V M t))) (by rw [norm_neg]; linarith)).2.2 f; gcongr
    _ = _ := by ring

/-- Three properties. -/
structure SRS (b : ℝ) (T : XR D →L[ℂ] XR D) : Prop where
  sym : ∀ f g, pair (muR D) (T f) g = pair (muR D) f (T g)
  real : ∀ f, T (star f) = star (T f)
  sup : ∀ f, SupB b D (T f)

theorem rsmul_apply (t : ℝ) (T : XR D →L[ℂ] XR D) (f : XR D) : (t • T) f = (t : ℂ) • T f := rfl

theorem star_rsmul (t : ℝ) (f : XR D) : star ((t : ℂ) • f) = (t : ℂ) • star f := by rw [lstar_smul, Complex.conj_ofReal]

theorem rs_zero (T : XR D →L[ℂ] XR D) : (0 : ℝ) • T = 0 := by ext1 f; rw [rsmul_apply]; simp
theorem rs_one (T : XR D →L[ℂ] XR D) : (1 : ℝ) • T = T := by ext1 f; rw [rsmul_apply]; simp
theorem rs_negone (T : XR D →L[ℂ] XR D) : (-1 : ℝ) • T = -T := by ext1 f; rw [rsmul_apply]; simp

theorem SRS.lin {b : ℝ} {T T' : XR D →L[ℂ] XR D} (h : SRS b T) (h' : SRS b T') (s t : ℝ) : SRS b (s • T + t • T') := by
  refine ⟨fun f g => ?_, fun f => ?_, fun f => ?_⟩
  · rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, rsmul_apply, rsmul_apply, rsmul_apply, rsmul_apply]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, h.sym, h'.sym]
  · rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, rsmul_apply, rsmul_apply, rsmul_apply, rsmul_apply, h.real, h'.real, lstar_add,
      star_rsmul, star_rsmul]
  · have : (s • T + t • T') f = (s : ℂ) • T f + (t : ℂ) • T' f := rfl
    rw [this]; exact ((h.sup f).smul _).add ((h'.sup f).smul _)

theorem SRS.res {b : ℝ} {G K : XR D →L[ℂ] XR D} (hG : ∀ f g, pair (muR D) (G f) g = pair (muR D) f (G g)) (hGr : ∀ f, G (star f) = star (G f)) (hK : SRS b K)
    (h : ‖G.comp K‖ ≤ 1 / 2) : SRS b (K.comp (ivO (G.comp K))) :=
  ⟨fun f g => sym_res hG hK.sym h f g, fun f => by rw [ContinuousLinearMap.comp_apply, real_res hGr hK.real h, hK.real]; rfl, fun f => hK.sup _⟩

theorem Kct_SRS {b k : ℝ} {q : E3 → ℝ} (hMq : MulBy M q) (hq : ∀ x ∉ ball (0 : E3) b, q x = 0) {v e t : ℝ} (hV : ‖Vre k D‖ ≤ v) (hM : ‖M‖ ≤ e) (h : v * e ≤ 1 / 8) (hv : 0 ≤ v)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : SRS b (Kct (Vre k D) M t) ∧ SRS b (Ddt (Vre k D) M) := by
  have hm : SRS b M := ⟨hMq.sym, hMq.real, hMq.sup hq⟩
  have hm' : SRS b (-M) := ⟨hMq.neg.sym, hMq.neg.real, hMq.neg.sup fun x hx => by rw [hq x hx, neg_zero]⟩
  have t1 : SRS b (Tp (Vre k D) M) := SRS.res (Vre_symm k D) (V_star k D) hm (Tp_norm hV hM h hv).1
  have t2 : SRS b (Tp (Vre k D) (-M)) := SRS.res (Vre_symm k D) (V_star k D) hm' (Tp_norm hV (by rw [norm_neg]; exact hM) h hv).1
  have d1 : SRS b (Dt (Vre k D) M t) := t2.lin t1 (1 - t) t
  constructor
  · have e : -((Vre k D).comp (Dt (Vre k D) M t)) = (-(Vre k D)).comp (Dt (Vre k D) M t) := rfl
    rw [Kct, e]
    refine SRS.res (fun f g => ?_) (fun f => ?_) d1 (by rw [← e, norm_neg]; exact (Dt_norm hV hM h hv h0 h1).2.1.trans (by norm_num))
    · simp only [ContinuousLinearMap.neg_apply, map_neg, Vre_symm]
    · simp only [ContinuousLinearMap.neg_apply, V_star, lstar_neg]
  · have := t1.lin t2 1 (-1)
    have e : Ddt (Vre k D) M = (1 : ℝ) • Tp (Vre k D) M + (-1 : ℝ) • Tp (Vre k D) (-M) := by rw [Ddt, rs_one, rs_negone, sub_eq_add_neg]
    rw [e]; exact this

/-- Endpoints. -/
theorem Kct_ends {v e : ℝ} (hV : ‖V‖ ≤ v) (hM : ‖M‖ ≤ e) (h : v * e ≤ 1 / 8) (hv : 0 ≤ v) : Kct V M 0 = -M ∧ Kct V M 1 = M := by
  have key : ∀ N : XR D →L[ℂ] XR D, ‖N‖ ≤ e → (Tp V N).comp (ivO (-(V.comp (Tp V N)))) = N := by
    intro N hN
    obtain ⟨a1, a2⟩ := Tp_norm hV hN h hv
    have he : 0 ≤ e := (norm_nonneg _).trans hN
    have a3 : ‖-(V.comp (Tp V N))‖ ≤ 1 / 2 := by rw [norm_neg]; exact (comp_small hV a2 hv).trans (by linarith)
    ext1 f
    have b1 : f - (V.comp N) f = ivO (-(V.comp (Tp V N))) f := by
      refine ivO_uniq a3 ?_
      have c1 := (ivO_spec a1).2.1 f
      simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply]
      have : Tp V N (f - V (N f)) = N f := by
        show N (ivO (V.comp N) (f - (V.comp N) f)) = N f
        rw [c1]
      rw [this, ← sub_eq_add_neg]
    rw [ContinuousLinearMap.comp_apply, ← b1, Tp, ContinuousLinearMap.comp_apply, (ivO_spec a1).2.1 f]
  constructor
  · have : Dt V M 0 = Tp V (-M) := by rw [Dt, sub_zero, rs_one, rs_zero, add_zero]
    rw [Kct, this]; exact key _ (by rw [norm_neg]; exact hM)
  · have : Dt V M 1 = Tp V M := by rw [Dt, sub_self, rs_zero, rs_one, zero_add]
    rw [Kct, this]; exact key _ hM

/-- Derivative. -/
theorem Kct_deriv {v e t : ℝ} (hV : ‖V‖ ≤ v) (hM : ‖M‖ ≤ e) (h : v * e ≤ 1 / 8) (hv : 0 ≤ v) (h0 : 0 ≤ t) (h1 : t ≤ 1) : HasDerivAt (Kct V M) (Kcd V M t) t := by
  obtain ⟨-, a2, a3⟩ := Dt_norm hV hM h hv h0 h1
  have hD : HasDerivAt (Dt V M) (Ddt V M) t := by
    have b1 : HasDerivAt (fun t : ℝ => (1 - t) • Tp V (-M)) (-Tp V (-M)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (Tp V (-M))
      simpa using this
    have b2 : HasDerivAt (fun t : ℝ => t • Tp V M) ((1 : ℝ) • Tp V M) t := (hasDerivAt_id t).smul_const (Tp V M)
    have b3 := b1.add b2
    refine b3.congr_deriv ?_
    show -Tp V (-M) + (1 : ℝ) • Tp V M = Ddt V M
    rw [rs_one, Ddt]; abel
  obtain ⟨u, hu⟩ : ∃ u : (XR D →L[ℂ] XR D)ˣ, (u : XR D →L[ℂ] XR D) = 1 + Dt V M t * V := by
    have := isUnit_one_sub_of_norm_lt_one (x := -((Dt V M t).comp V)) (by rw [norm_neg]; linarith)
    obtain ⟨u, hu⟩ := this; exact ⟨u, by rw [hu, sub_neg_eq_add]; rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : (XR D →L[ℂ] XR D)ˣ, (w : XR D →L[ℂ] XR D) = 1 + V * Dt V M t := by
    have := isUnit_one_sub_of_norm_lt_one (x := -(V.comp (Dt V M t))) (by rw [norm_neg]; linarith)
    obtain ⟨w, hw⟩ := this; exact ⟨w, by rw [hw, sub_neg_eq_add]; rfl⟩
  obtain ⟨Der, hDer, hDf⟩ := Kc_hasFDerivAt (𝕜 := ℂ) V (Dt V M t) u w hu hw
  have h3 := (hDer.restrictScalars ℝ).comp_hasDerivAt t hD
  have e1 : Kct V M = (fun D' => D' * Ring.inverse (1 + V * D')) ∘ Dt V M := by
    funext s; rw [Function.comp_apply, Kct, ivO, sub_neg_eq_add]; rfl
  have iu : (↑u⁻¹ : XR D →L[ℂ] XR D) = ivO (-((Dt V M t).comp V)) := by
    rw [ivO, sub_neg_eq_add, show (1 : XR D →L[ℂ] XR D) + (Dt V M t).comp V = u from hu.symm, Ring.inverse_unit]
  have iw : (↑w⁻¹ : XR D →L[ℂ] XR D) = ivO (-(V.comp (Dt V M t))) := by
    rw [ivO, sub_neg_eq_add, show (1 : XR D →L[ℂ] XR D) + V.comp (Dt V M t) = w from hw.symm, Ring.inverse_unit]
  rw [e1]
  refine h3.congr_deriv ?_
  change Der (Ddt V M) = _
  rw [hDf, iu, iw]; rfl

/-- `(I+VD)^{-1} = I - VK_c`, `(f,K̇_cg) = ((I-VK_c)f, Ḋ(I-VK_c)g)`. -/
theorem Kcd_pair {b k : ℝ} {q : E3 → ℝ} (hMq : MulBy M q) (hq : ∀ x ∉ ball (0 : E3) b, q x = 0) {v e t : ℝ} (hV : ‖Vre k D‖ ≤ v) (hM : ‖M‖ ≤ e) (h : v * e ≤ 1 / 8) (hv : 0 ≤ v)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (f g : XR D) : pair (muR D) f (Kcd (Vre k D) M t g) =
      pair (muR D) (f - Vre k D (Kct (Vre k D) M t f)) (Ddt (Vre k D) M (g - Vre k D (Kct (Vre k D) M t g))) := by
  obtain ⟨-, a2, a3⟩ := Dt_norm hV hM h hv h0 h1
  obtain ⟨V, hVd⟩ : ∃ V, V = Vre k D := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = Dt V M t := ⟨_, rfl⟩
  have hVs : ∀ f g, pair (muR D) (V f) g = pair (muR D) f (V g) := by rw [hVd]; exact Vre_symm k D
  have hΔs : ∀ f g, pair (muR D) (Δ f) g = pair (muR D) f (Δ g) := by
    have hm : SRS b M := ⟨hMq.sym, hMq.real, hMq.sup hq⟩
    have hm' : SRS b (-M) := ⟨hMq.neg.sym, hMq.neg.real, hMq.neg.sup fun x hx => by rw [hq x hx, neg_zero]⟩
    have t1 : SRS b (Tp (Vre k D) M) := SRS.res (Vre_symm k D) (V_star k D) hm (Tp_norm hV hM h hv).1
    have t2 : SRS b (Tp (Vre k D) (-M)) := SRS.res (Vre_symm k D) (V_star k D) hm' (Tp_norm hV (by rw [norm_neg]; exact hM) h hv).1
    rw [hΔ, hVd]; exact (t2.lin t1 (1 - t) t).sym
  rw [← hVd] at a2 a3 ⊢
  rw [← hΔ] at a2 a3
  have h2 : ‖-(V.comp Δ)‖ ≤ 1 / 2 := by rw [norm_neg]; linarith
  have h3 : ‖-(Δ.comp V)‖ ≤ 1 / 2 := by rw [norm_neg]; linarith
  have s1 : ∀ f, f - V (Kct V M t f) = ivO (-(V.comp Δ)) f := fun f => by
    have := (ivO_spec h2).1 f
    rw [ContinuousLinearMap.neg_apply, sub_neg_eq_add] at this
    have e : V (Kct V M t f) = (V.comp Δ) (ivO (-(V.comp Δ)) f) := by rw [Kct, ← hΔ]; rfl
    rw [e, sub_eq_iff_eq_add]; exact this.symm
  rw [s1, s1, Kcd, ← hΔ]
  simp only [ContinuousLinearMap.comp_apply]
  -- transpose
  obtain ⟨y, hy⟩ : ∃ y, y = Ddt V M (ivO (-(V.comp Δ)) g) := ⟨_, rfl⟩
  rw [← hy]
  obtain ⟨p, hp⟩ : ∃ p, p = ivO (-(V.comp Δ)) f := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ivO (-(Δ.comp V)) y := ⟨_, rfl⟩
  have e1 := (ivO_spec h2).1 f
  have e2 := (ivO_spec h3).1 y
  rw [← hp, ContinuousLinearMap.neg_apply, sub_neg_eq_add, ContinuousLinearMap.comp_apply] at e1
  rw [← hr, ContinuousLinearMap.neg_apply, sub_neg_eq_add, ContinuousLinearMap.comp_apply] at e2
  rw [← hp, ← hr, ← e1, ← e2, map_add, map_add, ContinuousLinearMap.add_apply, hVs, hΔs]

end path

/-! ### Parity -/
section odd
variable {D : ℝ}

theorem Dd_anti (O : E3 ≃ₗᵢ[ℝ] E3) {k : ℝ} {M : XR D →L[ℂ] XR D} {q : E3 → ℝ} (hMq : MulBy M q) (hq : ∀ x, q (O x) = -q x) {v e : ℝ} (hV : ‖Vre k D‖ ≤ v) (hM : ‖M‖ ≤ e)
    (h : v * e ≤ 1 / 8) (hv : 0 ≤ v) (f : XR D) : Uo O D (Ddt (Vre k D) M f) = -(Ddt (Vre k D) M (Uo O D f)) := by
  have key : ∀ (N : XR D →L[ℂ] XR D) (q' : E3 → ℝ), MulBy N q' → (∀ x, q' (O x) = -q' x) → ‖N‖ ≤ e → ∀ f, Uo O D (Tp (Vre k D) N f) = Tp (Vre k D) (-N) (Uo O D f) := by
    intro N q' hN hq' hNe f
    have a1 := (Tp_norm hV hNe h hv).1
    have a2 := (Tp_norm (M := -N) hV (by rw [norm_neg]; exact hNe) h hv).1
    obtain ⟨p, hp⟩ : ∃ p, p = ivO ((Vre k D).comp N) f := ⟨_, rfl⟩
    have e1 := (ivO_spec a1).1 f
    rw [← hp, sub_eq_iff_eq_add] at e1
    have e2 : Uo O D p = ivO ((Vre k D).comp (-N)) (Uo O D f) := by
      refine ivO_uniq a2 ?_
      conv_lhs => rw [e1]
      rw [map_add, ContinuousLinearMap.comp_apply, Uo_V, Uo_mul O hN hq']; rfl
    have e3 : Tp (Vre k D) N f = N p := by rw [Tp, ContinuousLinearMap.comp_apply, ← hp]
    rw [e3, Uo_mul O hN hq', e2]; rfl
  rw [Ddt, ContinuousLinearMap.sub_apply, map_sub, key M q hMq hq hM, key (-M) _ hMq.neg (fun x => by rw [hq]) (by rw [norm_neg]; exact hM), neg_neg, ContinuousLinearMap.sub_apply]
  abel

/-- The span of the eigenvectors with eigenvalues `e^{iπj/J}`, `|j| ≤ m`. -/
noncomputable def Az (O : E3 ≃ₗᵢ[ℝ] E3) (D : ℝ) (J m : ℕ) : Submodule ℂ (XR D) :=
  Submodule.span ℂ {f | ∃ j : ℤ, |j| ≤ m ∧ Uo O D f = Complex.exp (Complex.I * (Real.pi * j / J)) • f}

theorem Az_mem {O : E3 ≃ₗᵢ[ℝ] E3} {J m : ℕ} {f : XR D} {j : ℤ} (hj : |j| ≤ m) (h : Uo O D f = Complex.exp (Complex.I * (Real.pi * j / J)) • f) : f ∈ Az O D J m :=
  Submodule.subset_span ⟨j, hj, h⟩

theorem Az_V {O : E3 ≃ₗᵢ[ℝ] E3} {J m : ℕ} (k : ℝ) {f : XR D} (hf : f ∈ Az O D J m) : Vre k D f ∈ Az O D J m := by
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨j, hj, h⟩ := hf; exact Az_mem hj (by rw [Uo_V, h, map_smul])
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [map_smul]; exact Submodule.smul_mem _ _ hf

/-- **(odd)**. -/
theorem odd_zero {O : E3 ≃ₗᵢ[ℝ] E3} {k : ℝ} {M : XR D →L[ℂ] XR D} {q : E3 → ℝ} (hMq : MulBy M q) (hq : ∀ x, q (O x) = -q x) {v e : ℝ} (hV : ‖Vre k D‖ ≤ v) (hM : ‖M‖ ≤ e)
    (h : v * e ≤ 1 / 8) (hv : 0 ≤ v) {J m : ℕ} (hJ : 2 * m < J) {f g : XR D} (hf : f ∈ Az O D J m) (hg : g ∈ Az O D J m) : pair (muR D) f (Ddt (Vre k D) M g) = 0 := by
  have one : ∀ (f g : XR D) (i j : ℤ), |i| ≤ m → |j| ≤ m → Uo O D f = Complex.exp (Complex.I * (Real.pi * i / J)) • f → Uo O D g = Complex.exp (Complex.I * (Real.pi * j / J)) • g →
      pair (muR D) f (Ddt (Vre k D) M g) = 0 := by
    intro f g i j hi hj hf hg
    obtain ⟨P, hP⟩ : ∃ P, P = pair (muR D) f (Ddt (Vre k D) M g) := ⟨_, rfl⟩
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.pi * (i + j) / J := ⟨_, rfl⟩
    have h1 : P = -(Complex.exp (θ * Complex.I)) * P := by
      conv_lhs => rw [hP, ← Uo_pair O, Dd_anti O hMq hq hV hM h hv, hf, hg]
      rw [map_smul, map_smul, map_neg, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← hP, hθ]
      have : Complex.exp (((Real.pi * (i + j) / J : ℝ) : ℂ) * Complex.I) = Complex.exp (Complex.I * (Real.pi * i / J)) * Complex.exp (Complex.I * (Real.pi * j / J)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    rw [← hP]
    by_contra hne
    have h2 : Complex.exp (θ * Complex.I) = -1 := by
      have : (1 + Complex.exp (θ * Complex.I)) * P = 0 := by linear_combination h1
      have := (mul_eq_zero.mp this).resolve_right hne
      linear_combination this
    have h3 : Real.cos θ = -1 := by
      have := congrArg Complex.re h2
      rwa [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re] at this
    have hJ0 : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
    have hij : |((i + j : ℤ) : ℝ)| < J := by
      have h4 := abs_add_le i j
      have : |i + j| < (J : ℤ) := by omega
      exact_mod_cast this
    have hpi := Real.pi_pos
    have h5 : |θ| < Real.pi := by
      rw [hθ, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hJ0, div_lt_iff₀ hJ0]
      push_cast at hij; gcongr
    have h6 : Real.cos Real.pi < Real.cos |θ| := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl h5
    rw [Real.cos_abs, Real.cos_pi, h3] at h6
    exact lt_irrefl _ h6
  induction hf using Submodule.span_induction with
  | zero => rw [map_zero, ContinuousLinearMap.zero_apply]
  | add f f' _ _ hf hf' => rw [map_add, ContinuousLinearMap.add_apply, hf, hf', add_zero]
  | smul c f _ hf => erw [map_smul, ContinuousLinearMap.smul_apply, hf, smul_zero]
  | mem f hf =>
    obtain ⟨i, hi, hfi⟩ := hf
    induction hg using Submodule.span_induction with
    | zero => rw [map_zero, map_zero]
    | add g g' _ _ hg hg' => rw [map_add, map_add, hg, hg', add_zero]
    | smul c g _ hg => erw [map_smul, map_smul, hg, smul_zero]
    | mem g hg => obtain ⟨j, hj, hgj⟩ := hg; exact one f g i j hi hj hfi hgj

end odd

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Kct_SRS
#print axioms PaperVerify.IM8.Kct_ends
#print axioms PaperVerify.IM8.Kct_deriv
#print axioms PaperVerify.IM8.Kcd_pair
#print axioms PaperVerify.IM8.odd_zero
