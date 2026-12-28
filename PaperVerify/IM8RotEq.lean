import PaperVerify.IM8AnalyticReal

/-!
# (eq:rot): `W_q(Ox, Oy) = W_{q∘O}(x, y)`

`W_q` is defined by (eq:vol) (`IM8AnalyticConcrete.Wq`), `O` is a linear isometry of ℝ³, and `O⁻¹(D) = D`.
Proof: `(Tu)(x) = u(Ox)` is an invertible operator on `L²(D)`, `TV = VT` (the kernel depends only on the
distance), `TQ_q = Q_{q∘O}T`, `Tφ_{Oy} = φ_y`, and `T` preserves the bilinear pairing; hence
`T(I−VQ_q)⁻¹ = (I−VQ_{q∘O})⁻¹T`.
Uniqueness of outgoing solutions, which the paper uses, is not needed, nor is (b).
* `inverse_intertwine`, `Vc_comm`, `Q_comm`, `phi_comm`, `pair_comp`; **`eq_rot`**.
-/

open MeasureTheory Metric Set
open scoped BoundedContinuousFunction

local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace PaperVerify.IM8

theorem inverse_intertwine {A : Type*} [Ring A] {a a' T S : A} (hTS : T * S = 1) (hST : S * T = 1)
    (h : T * a = a' * T) : T * Ring.inverse a = Ring.inverse a' * T := by
  have ha' : a' = T * a * S := by rw [h, mul_assoc, hTS, mul_one]
  have ha : a = S * a' * T := by rw [mul_assoc, ← h, ← mul_assoc, hST, one_mul]
  let uT : Aˣ := ⟨T, S, hTS, hST⟩
  let uS : Aˣ := ⟨S, T, hST, hTS⟩
  by_cases hu : IsUnit a
  · have hu' : IsUnit a' := by rw [ha']; exact (uT.isUnit.mul hu).mul uS.isUnit
    calc T * Ring.inverse a = (Ring.inverse a' * a') * (T * Ring.inverse a) := by
          rw [Ring.inverse_mul_cancel _ hu', one_mul]
      _ = Ring.inverse a' * (T * a) * Ring.inverse a := by rw [h]; noncomm_ring
      _ = Ring.inverse a' * T * (a * Ring.inverse a) := by noncomm_ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hu, mul_one]
  · have hu' : ¬ IsUnit a' := fun hc => hu (by rw [ha]; exact (uS.isUnit.mul hc).mul uT.isUnit)
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', mul_zero, zero_mul]

variable (O : R3 ≃ₗᵢ[ℝ] R3) {D : Set R3}

theorem O_mp (hO : ∀ x, O x ∈ D ↔ x ∈ D) :
    MeasurePreserving O (volume.restrict D) (volume.restrict D) := by
  have h := (O.measurePreserving).restrict_preimage_emb O.toHomeomorph.measurableEmbedding D
  have e : O ⁻¹' D = D := Set.ext fun x => hO x
  rwa [e] at h

theorem O_symm_mem (hO : ∀ x, O x ∈ D ↔ x ∈ D) : ∀ x, O.symm x ∈ D ↔ x ∈ D := fun x => by
  rw [← hO (O.symm x), O.apply_symm_apply]

/-- `(Tu)(x) = u(Ox)`. -/
noncomputable def TO (hO : ∀ x, O x ∈ D ↔ x ∈ D) :
    Lp ℂ 2 (volume.restrict D) →L[ℂ] Lp ℂ 2 (volume.restrict D) :=
  (Lp.compMeasurePreservingₗᵢ ℂ O (O_mp O hO)).toContinuousLinearMap

theorem TO_ae (hO : ∀ x, O x ∈ D ↔ x ∈ D) (u : Lp ℂ 2 (volume.restrict D)) :
    (TO O hO u : R3 → ℂ) =ᵐ[volume.restrict D] fun x => u (O x) :=
  Lp.coeFn_compMeasurePreserving u (O_mp O hO)

theorem TO_inv (hO : ∀ x, O x ∈ D ↔ x ∈ D) :
    TO O hO * TO O.symm (O_symm_mem O hO) = 1 ∧ TO O.symm (O_symm_mem O hO) * TO O hO = 1 := by
  constructor
  · ext1 u
    refine Lp.ext ?_
    have h1 := TO_ae O hO (TO O.symm (O_symm_mem O hO) u)
    have h2 := (O_mp O hO).quasiMeasurePreserving.ae_eq_comp (TO_ae O.symm (O_symm_mem O hO) u)
    filter_upwards [h1, h2] with x h1 h2
    show (TO O hO (TO O.symm (O_symm_mem O hO) u) : R3 → ℂ) x = u x
    rw [h1]; simpa [Function.comp] using h2
  · ext1 u
    refine Lp.ext ?_
    have h1 := TO_ae O.symm (O_symm_mem O hO) (TO O hO u)
    have h2 := (O_mp O.symm (O_symm_mem O hO)).quasiMeasurePreserving.ae_eq_comp (TO_ae O hO u)
    filter_upwards [h1, h2] with x h1 h2
    show (TO O.symm (O_symm_mem O hO) (TO O hO u) : R3 → ℂ) x = u x
    rw [h1]; simpa [Function.comp] using h2

theorem pair_comp (hO : ∀ x, O x ∈ D ↔ x ∈ D) (u v : Lp ℂ 2 (volume.restrict D)) :
    pair (volume.restrict D) (TO O hO u) (TO O hO v) = pair (volume.restrict D) u v := by
  rw [pair_apply, pair_apply]
  rw [← (O_mp O hO).integral_comp O.toHomeomorph.measurableEmbedding (fun x => u x * v x)]
  refine integral_congr_ae ?_
  filter_upwards [TO_ae O hO u, TO_ae O hO v] with x h1 h2
  rw [h1, h2]

theorem Q_comm (hO : ∀ x, O x ∈ D ↔ x ∈ D) {q q' : R3 →ᵇ ℂ} (hq : ∀ x, q' x = q (O x)) :
    TO O hO * Qmul D q = Qmul D q' * TO O hO := by
  ext1 u
  refine Lp.ext ?_
  have h1 := TO_ae O hO (Qmul D q u)
  have h2 := (O_mp O hO).quasiMeasurePreserving.ae_eq_comp
    (mulOp_ae (volume.restrict D) q.continuous.stronglyMeasurable (fun x => q.norm_coe_le_norm x) u)
  have h3 := mulOp_ae (volume.restrict D) q'.continuous.stronglyMeasurable
    (fun x => q'.norm_coe_le_norm x) (TO O hO u)
  filter_upwards [h1, h2, h3, TO_ae O hO u] with x h1 h2 h3 h4
  show (TO O hO (Qmul D q u) : R3 → ℂ) x = (Qmul D q' (TO O hO u) : R3 → ℂ) x
  rw [h1, show (Qmul D q' (TO O hO u) : R3 → ℂ) x = q' x * (TO O hO u : R3 → ℂ) x from h3, h4, hq]
  exact h2

theorem PhiK_rot (kk : ℝ) (x z : R3) : PhiK kk (O x, O z) = PhiK kk (x, z) := by
  simp only [PhiK, ← map_sub, O.norm_map]

theorem Vc_comm (hO : ∀ x, O x ∈ D ↔ x ∈ D) (kk : ℝ) (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) : TO O hO * Vc kk hDm hD = Vc kk hDm hD * TO O hO := by
  ext1 u
  refine Lp.ext ?_
  have h1 := TO_ae O hO (Vc kk hDm hD u)
  have hV := Vop_apply_ae (volume.restrict D) (PhiK_measurable kk) (PhiK_L2_fin kk hDm hD)
  have h2 := (O_mp O hO).quasiMeasurePreserving.ae_eq_comp (hV u)
  have h3 := hV (TO O hO u)
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  show (TO O hO (Vc kk hDm hD u) : R3 → ℂ) x = (Vc kk hDm hD (TO O hO u) : R3 → ℂ) x
  rw [h1, show (Vc kk hDm hD (TO O hO u) : R3 → ℂ) x = _ from h3,
    show (Vc kk hDm hD u : R3 → ℂ) (O x) = _ from h2]
  show ∫ z, PhiK kk (O x, z) * u z ∂(volume.restrict D) =
    ∫ z, PhiK kk (x, z) * (TO O hO u : R3 → ℂ) z ∂(volume.restrict D)
  rw [← (O_mp O hO).integral_comp O.toHomeomorph.measurableEmbedding
    (fun z => PhiK kk (O x, z) * u z)]
  refine integral_congr_ae ?_
  filter_upwards [TO_ae O hO u] with z hz
  rw [hz, PhiK_rot]

theorem csq_embC (x z : R3) : csq (embC x) (embC z) = ((‖x - z‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [csq, embC]

theorem PhiD_rot (hO : ∀ x, O x ∈ D ↔ x ∈ D) (kk : ℝ) (y x : R3) :
    PhiD kk D (embC (O y)) (O x) = PhiD kk D (embC y) x := by
  unfold PhiD
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx, indicator_of_mem ((hO x).mpr hx)]
    unfold Phic
    rw [csq_embC, csq_embC, ← map_sub, O.norm_map]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((hO x).mp h))]

theorem phi_comm (hO : ∀ x, O x ∈ D ↔ x ∈ D) (hDf : volume D ≠ ⊤) (kk : ℝ) (y : R3) :
    haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
    TO O hO (L2lift (volume.restrict D) (PhiD kk D) (embC (O y))) =
      L2lift (volume.restrict D) (PhiD kk D) (embC y) := by
  haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  have hfun : (PhiD kk D (embC (O y))) ∘ O = PhiD kk D (embC y) :=
    funext fun x => PhiD_rot O hO kk y x
  have hfun' : (PhiD kk D (embC y)) ∘ O.symm = PhiD kk D (embC (O y)) := funext fun x => by
    have h := PhiD_rot O hO kk y (O.symm x)
    rw [O.apply_symm_apply] at h; exact h.symm
  have hiff : MemLp (PhiD kk D (embC (O y))) 2 (volume.restrict D) ↔
      MemLp (PhiD kk D (embC y)) 2 (volume.restrict D) := by
    constructor
    · intro h; rw [← hfun]; exact h.comp_measurePreserving (O_mp O hO)
    · intro h; rw [← hfun']
      exact h.comp_measurePreserving (O_mp O.symm (O_symm_mem O hO))
  by_cases h : MemLp (PhiD kk D (embC (O y))) 2 (volume.restrict D)
  · rw [L2lift_eq h, L2lift_eq (hiff.mp h)]
    refine Lp.ext ?_
    have h1 := TO_ae O hO (h.toLp _)
    have h2 := (O_mp O hO).quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp
    filter_upwards [h1, h2, (hiff.mp h).coeFn_toLp] with x h1 h2 h3
    rw [h1, h3]
    exact h2.trans (PhiD_rot O hO kk y x)
  · have h' := fun hc => h (hiff.mpr hc)
    unfold L2lift
    rw [dif_neg h, dif_neg h', map_zero]

/-- **(eq:rot)**. -/
theorem eq_rot (hO : ∀ x, O x ∈ D ↔ x ∈ D) (kk : ℝ) (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) {q q' : R3 →ᵇ ℂ} (hq : ∀ x, q' x = q (O x)) (x y : R3) :
    Wq kk hDm hD q (embC (O x)) (embC (O y)) = Wq kk hDm hD q' (embC x) (embC y) := by
  have hDf : volume D ≠ ⊤ := ((measure_mono hD).trans_lt measure_ball_lt_top).ne
  haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  obtain ⟨hTS, hST⟩ := TO_inv O hO
  have hcomm : TO O hO * (1 - Vc kk hDm hD * Qmul D q) =
      (1 - Vc kk hDm hD * Qmul D q') * TO O hO := by
    rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, Vc_comm, mul_assoc, Q_comm O hO hq,
      ← mul_assoc]
  have hinv := inverse_intertwine hTS hST hcomm
  unfold Wq
  rw [← pair_comp O hO, phi_comm O hO hDf]
  congr 1
  have e1 : ∀ v, TO O hO (Qmul D q v) = Qmul D q' (TO O hO v) := fun v =>
    congrArg (fun A => A v) (Q_comm O hO hq)
  rw [e1]
  congr 1
  have e2 := congrArg (fun A => A (L2lift (volume.restrict D) (PhiD kk D) (embC (O y)))) hinv
  refine e2.trans ?_
  exact congrArg (fun v => (Ring.inverse ((1 : Lp ℂ 2 (volume.restrict D) →L[ℂ]
    Lp ℂ 2 (volume.restrict D)) - Vc kk hDm hD * Qmul D q')) v) (phi_comm O hO hDf kk y)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.eq_rot
