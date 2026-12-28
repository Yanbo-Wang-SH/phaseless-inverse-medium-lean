import PaperVerify.IM8VSymm
import PaperVerify.IM8KernelEta
import PaperVerify.IM8IntOp5
import PaperVerify.IM8AnalyticCond

/-!
# lem:analytic: inserting inputs (a) and (c) into the conditional version

`X = L²(D)`, `B(u,v) = ∫_D uv`, `V` has kernel `Φ(x,z) = e^{ik|x−z|}/(4π|x−z|)` ((a)),
`Q_q` is multiplication by `q` (`q` ranges over a compact parameter space `P`, mapped continuously into
`C_b(ℝ³)`, i.e. the `C⁰` topology), `φ(y) = Φ(·,y)|_D` ((c), `y ∈ ℰ_η`). The only remaining hypothesis is
`hinj` (`v = VQ_q v ⇒ v = 0`; the paper uses Rellich's lemma and a Fourier argument, i.e. input (b)). Conclusion:
`W_q(x,y) = B(φ(x), Q_q (I − VQ_q)^{-1} φ(y))` is holomorphic, uniformly bounded and symmetric on
`ℰ_η × ℰ_η`, and uniformly continuous in `q`.
-/

open MeasureTheory Metric Set Topology BoundedContinuousFunction

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem PhiK_symm (kk : ℝ) (x z : R3) : PhiK kk (x, z) = PhiK kk (z, x) := by
  simp only [PhiK, norm_sub_rev]

/-- `Q_q`: multiplication by `q`. -/
noncomputable def Qmul (D : Set R3) (q : R3 →ᵇ ℂ) :
    Lp ℂ 2 (volume.restrict D) →L[ℂ] Lp ℂ 2 (volume.restrict D) :=
  mulOp (volume.restrict D) q.continuous.stronglyMeasurable (fun x => q.norm_coe_le_norm x)

theorem Qmul_lipschitz (D : Set R3) : LipschitzWith 1 (Qmul D) := by
  refine LipschitzWith.of_dist_le_mul fun q q' => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  rw [ContinuousLinearMap.sub_apply]
  exact mulOp_sub_le (volume.restrict D) q.continuous.stronglyMeasurable
    (fun x => q.norm_coe_le_norm x) q'.continuous.stronglyMeasurable
    (fun x => q'.norm_coe_le_norm x)
    (fun x => by rw [← BoundedContinuousFunction.sub_apply]; exact (q - q').norm_coe_le_norm x) u

/-- The volume potential operator `V`. -/
noncomputable def Vc (kk : ℝ) {D : Set R3} (hDm : MeasurableSet D) {R : ℝ} (hD : D ⊆ ball 0 R) :
    Lp ℂ 2 (volume.restrict D) →L[ℂ] Lp ℂ 2 (volume.restrict D) :=
  Vop (volume.restrict D) (PhiK_measurable kk) (PhiK_L2_fin kk hDm hD)

/-- The right-hand side of (eq:vol), `W_q(x,y) = B(φ(x), Q_q (I − VQ_q)^{-1} φ(y))`. -/
noncomputable def Wq (kk : ℝ) {D : Set R3} (hDm : MeasurableSet D) {R : ℝ} (hD : D ⊆ ball 0 R)
    (q : R3 →ᵇ ℂ) (x y : Fin 3 → ℂ) : ℂ :=
  pair (volume.restrict D) (L2lift (volume.restrict D) (PhiD kk D) x)
    (Qmul D q (Ring.inverse (1 - Vc kk hDm hD * Qmul D q) (L2lift (volume.restrict D) (PhiD kk D) y)))

/-- **lem:analytic (concrete form, with input (b) as the only hypothesis)**. -/
theorem lem_analytic_concrete (kk : ℝ) {D Er : Set R3} (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) {d0 CD η : ℝ} (hd0 : 0 < d0) (hη : 0 < η)
    (hdist : ∀ e ∈ Er, ∀ x ∈ D, d0 ≤ ‖e - x‖ ∧ ‖e - x‖ ≤ CD)
    (hsmall : 4 * CD * η + 4 * η ^ 2 ≤ d0 ^ 2 / 2)
    {P : Type*} [TopologicalSpace P] [CompactSpace P] (qf : P → (R3 →ᵇ ℂ)) (hqf : Continuous qf)
    (hinj : ∀ q v, Vc kk hDm hD (Qmul D (qf q) v) = v → v = 0) :
    ∃ Λ0 : ℝ,
      (∀ q, DifferentiableOn ℂ (fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => Wq kk hDm hD (qf q) p.1 p.2)
        (Eeta Er η ×ˢ Eeta Er η)) ∧
      (∀ q, ∀ x ∈ Eeta Er η, ∀ y ∈ Eeta Er η, ‖Wq kk hDm hD (qf q) x y‖ ≤ Λ0) ∧
      (∀ q x y, Wq kk hDm hD (qf q) x y = Wq kk hDm hD (qf q) y x) ∧
      (∀ q0, ∀ ε > 0, ∀ᶠ q in 𝓝 q0, ∀ x ∈ Eeta Er η, ∀ y ∈ Eeta Er η,
        ‖Wq kk hDm hD (qf q) x y - Wq kk hDm hD (qf q0) x y‖ ≤ ε) := by
  have hDf : volume D ≠ ⊤ := ((measure_mono hD).trans_lt measure_ball_lt_top).ne
  obtain ⟨hφ, Mφ, hMφ⟩ := lem_analytic_c_eta kk hDm hDf hd0 hη hdist hsmall
  have hV : IsCompactOperator (Vc kk hDm hD) := by
    obtain ⟨V, hVc, hVae⟩ := lem_analytic_a kk hDm hD
    haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    exact Vop_compact_sep _ _ _
  exact lem_analytic_cond (pair (volume.restrict D)) (pair_symm _) hV
    (Vop_pair_symm _ _ _ fun x z => PhiK_symm kk x z)
    (fun q => Qmul D (qf q)) ((Qmul_lipschitz D).continuous.comp hqf)
    (fun q a b => mulOp_pair _ _ _ a b) hinj hφ hMφ

end PaperVerify.IM8

#print axioms PaperVerify.IM8.lem_analytic_concrete
