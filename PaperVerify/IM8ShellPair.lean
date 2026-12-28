import PaperVerify.IM8Scattered
import PaperVerify.IM8Res

/-!
# In place of lem:pair: a bilinear identity for shell sources

In lem:pair the paper writes the solution `u_j` in the ball by a surface source,
`u_j(z) = ∫_S G_j(z,y)f_j(y)dS`, with `f_j` given by the exterior Dirichlet problem.
Here a cutoff is used instead: `v_j = χu_j ∈ C²_c`, and `f_j = −(Δ+k²+q_j)v_j` is `≤ H_j` on the shell `Sh` and
`≤ ε` outside it.
* `rep_v`: `v = Φ∗(qv + f)` (`helm_rep`);
* `pot_pair`: `B((Φ∗h)|_D, g) = ∫_{Sh} h(x)B(φ_x,g)dx`, hence `|·| ≤ H|Sh| sup_x|B(φ_x,g)|`;
* **`shell_pair`**: `|∫_D (q₁−q₂)v₁v₂| ≤ |Sh|²H₁H₂ sup_{Sh²}|W₁−W₂| + C(H₁+H₂+ε)ε`.
No trace theorem, exterior Dirichlet-to-Neumann map or Hankel functions are needed. The algebraic part is (eq:res).
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace BoundedContinuousFunction ContDiff Topology

namespace PaperVerify.IM8

/-- `f = −(Δ+k²+q)v`. -/
noncomputable def srcF (k : ℝ) (q v : E3 → ℂ) (x : E3) : ℂ := -(Δ v x + (k : ℂ) ^ 2 * v x + q x * v x)

theorem srcF_cont {k : ℝ} {q v : E3 → ℂ} (hq : Continuous q) (hv : ContDiff ℝ 2 v) :
    Continuous (srcF k q v) :=
  (((IM3.continuous_laplacian_c hv).add (continuous_const.mul hv.continuous)).add (hq.mul hv.continuous)).neg

theorem srcF_supp {k : ℝ} {q v : E3 → ℂ} {β : ℝ} (hv : tsupport v ⊆ ball (0 : E3) β) {x : E3}
    (hx : x ∉ ball (0 : E3) β) : srcF k q v x = 0 := by
  have h1 : x ∉ tsupport v := fun h => hx (hv h)
  have h2 : v x = 0 := image_eq_zero_of_notMem_tsupport h1
  have h3 : Δ v x = 0 := by
    have h4 : v =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds h1] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [laplacian_congr_nhds h4 |>.self_of_nhds]
    exact congrFun (laplacian_const (E := E3) (c := (0 : ℂ))) x
  unfold srcF; rw [h2, h3]; simp

/-- The potential. -/
noncomputable def potF (k : ℝ) (f : E3 → ℂ) (x : E3) : ℂ := ∫ z, PhiK k (x, z) * f z

theorem fr3 : Module.finrank ℝ E3 = 3 := by simp

theorem inv_ball (x : E3) (r : ℝ) : IntegrableOn (fun z : E3 => ‖z - x‖⁻¹) (ball x r) := by
  have hF : IntegrableOn (fun w : E3 => ‖w‖⁻¹) (ball (0 : E3) r) := by
    have := integrableOn_inv_norm_sub_ball (volume : Measure E3) fr3 (0 : E3) r
    simpa using this
  have h1 := (hF.integrable_indicator measurableSet_ball).comp_sub_right x
  refine (integrable_indicator_iff measurableSet_ball).mp (h1.congr (Eventually.of_forall fun z => ?_))
  show (ball (0 : E3) r).indicator (fun w : E3 => ‖w‖⁻¹) (z - x) =
    (ball x r).indicator (fun z : E3 => ‖z - x‖⁻¹) z
  by_cases hz : z ∈ ball x r
  · have hz' : z - x ∈ ball (0 : E3) r := by rwa [mem_ball_zero_iff, ← dist_eq_norm, ← mem_ball]
    rw [indicator_of_mem hz, indicator_of_mem hz']
  · have hz' : z - x ∉ ball (0 : E3) r := by rwa [mem_ball_zero_iff, ← dist_eq_norm, ← mem_ball]
    rw [indicator_of_notMem hz, indicator_of_notMem hz']

theorem ker_int (k : ℝ) (x : E3) (r : ℝ) : IntegrableOn (fun z => PhiK k (x, z)) (ball x r) := by
  have hF := inv_ball x r
  have hm : AEStronglyMeasurable (fun z => PhiK k (x, z)) (volume.restrict (ball x r)) :=
    ((PhiK_measurable k).measurable.comp measurable_prodMk_left).aestronglyMeasurable
  refine Integrable.mono' hF hm (Eventually.of_forall fun z => ?_)
  have h := norm_PhiK_le k (x, z)
  rw [Real.rpow_neg_one] at h
  rwa [norm_sub_rev] at h

/-- `sup_{|x|<R} ∫_{B_β}|x−z|^{-1}dz`. -/
theorem pot_bound {R β : ℝ} (hR : 0 ≤ R) (hβ : 0 ≤ β) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℝ) (f : E3 → ℂ) (H : ℝ), 0 ≤ H →
    AEStronglyMeasurable f volume → (∀ z, ‖f z‖ ≤ H) → (∀ z, z ∉ ball (0 : E3) β → f z = 0) →
    ∀ x ∈ ball (0 : E3) R, Integrable (fun z => PhiK k (x, z) * f z) ∧ ‖potF k f x‖ ≤ C * H := by
  set I := ∫ w in ball (0 : E3) (R + β), ‖w‖⁻¹
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hJ : IntegrableOn (fun w : E3 => ‖w‖⁻¹) (ball 0 (R + β)) := by
    have := integrableOn_inv_norm_sub_ball (volume : Measure E3) fr3 (0 : E3) (R + β)
    simpa using this
  refine ⟨I, hI, fun k f H hH hf hfb hfs x hx => ?_⟩
  have hx' := mem_ball_zero_iff.mp hx
  have hdom : Integrable ((ball x (R + β)).indicator fun z => ‖z - x‖⁻¹ * H) := by
    refine (integrable_indicator_iff measurableSet_ball).mpr (Integrable.mul_const ?_ H)
    exact inv_ball x (R + β)
  have hle : ∀ z, ‖PhiK k (x, z) * f z‖ ≤ (ball x (R + β)).indicator (fun z => ‖z - x‖⁻¹ * H) z := by
    intro z
    by_cases hz : z ∈ ball (0 : E3) β
    · have h1 : z ∈ ball x (R + β) := by
        rw [mem_ball, dist_eq_norm]
        have := mem_ball_zero_iff.mp hz
        linarith [norm_sub_le z x]
      rw [indicator_of_mem h1, norm_mul]
      have h2 := norm_PhiK_le k (x, z)
      rw [Real.rpow_neg_one] at h2
      have h3 : ‖PhiK k (x, z)‖ ≤ ‖z - x‖⁻¹ := by rw [norm_sub_rev]; exact h2
      exact mul_le_mul h3 (hfb z) (norm_nonneg _) (by positivity)
    · rw [hfs z hz, mul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hm : AEStronglyMeasurable (fun z => PhiK k (x, z) * f z) volume :=
    ((PhiK_measurable k).measurable.comp measurable_prodMk_left).aestronglyMeasurable.mul hf
  refine ⟨hdom.mono' hm (Eventually.of_forall hle), ?_⟩
  refine (norm_integral_le_of_norm_le hdom (Eventually.of_forall hle)).trans (le_of_eq ?_)
  rw [integral_indicator measurableSet_ball, integral_mul_const]
  congr 1
  have h4 := (measurePreserving_sub_right (volume : Measure E3) x).setIntegral_preimage_emb
    (MeasurableEquiv.subRight x).measurableEmbedding (fun w => ‖w‖⁻¹) (ball 0 (R + β))
  have e6 : ball x (R + β) = (fun y : E3 => y - x) ⁻¹' ball 0 (R + β) := by
    ext z; simp [mem_ball, dist_eq_norm]
  rw [e6]; exact h4

theorem potF_meas (k : ℝ) {f : E3 → ℂ} (hf : StronglyMeasurable f) : StronglyMeasurable (potF k f) := by
  have h : StronglyMeasurable fun p : E3 × E3 => PhiK k p * f p.2 :=
    (PhiK_measurable k).mul (hf.comp_measurable measurable_snd)
  exact h.integral_prod_right'

/-- `v = Φ∗(qv + f)`. -/
theorem rep_v {k : ℝ} {q v : E3 → ℂ} (hv : ContDiff ℝ 2 v) (hvs : HasCompactSupport v) (x : E3) :
    v x = potF k (fun z => q z * v z + srcF k q v z) x := by
  have h := helm_rep fr3 k hv hvs x
  have e : potF k (fun z => q z * v z + srcF k q v z) x = -∫ z, Phi k (z - x) * (Δ v z + (k : ℂ) ^ 2 * v z) := by
    unfold potF
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show PhiK k (x, z) * (q z * v z + srcF k q v z) = -(Phi k (z - x) * (Δ v z + (k : ℂ) ^ 2 * v z))
    rw [PhiK_symm, PhiK_eq_Phi]; unfold srcF; ring
  rw [e, h, neg_neg]

section Ops

variable {k : ℝ} {D : Set E3} (hDm : MeasurableSet D) {R : ℝ} (hD : D ⊆ ball 0 R)

local notation "XX" => Lp ℂ 2 (volume.restrict D)

include hDm hD in
/-- Pairing of the potential of a shell source with `g`. -/
theorem pot_pair (hk : 0 < k) {Sh : Set E3} (hSm : MeasurableSet Sh) (hSf : volume Sh ≠ ⊤) {d : ℝ}
    (hd : 0 < d) (hdist : ∀ y ∈ Sh, ∀ x ∈ D, d ≤ ‖y - x‖) {h : E3 → ℂ} (hhm : StronglyMeasurable h) {H : ℝ}
    (hH : 0 ≤ H) (hhb : ∀ z, ‖h z‖ ≤ H) (hhs : ∀ z, z ∉ Sh → h z = 0) (w g : XX)
    (hw : (w : E3 → ℂ) =ᵐ[volume.restrict D] potF k h) {F : ℝ}
    (hF : ∀ x ∈ Sh, ‖pair (volume.restrict D) (L2lift (volume.restrict D) (PhiD k D) (embC x)) g‖ ≤ F) :
    ‖pair (volume.restrict D) w g‖ ≤ (volume Sh).toReal * H * F := by
  have hDf : volume D ≠ ⊤ := ((measure_mono hD).trans_lt measure_ball_lt_top).ne
  haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  haveI : IsFiniteMeasure (volume.restrict Sh) := isFiniteMeasure_restrict.mpr hSf
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hgi : Integrable g (volume.restrict D) := (Lp.memLp g).integrable (by norm_num)
  have hhi : Integrable h (volume.restrict Sh) :=
    Integrable.of_bound hhm.aestronglyMeasurable H (Eventually.of_forall hhb)
  have hint : Integrable (fun p : E3 × E3 => PhiK k p * (g p.1 * h p.2))
      ((volume.restrict D).prod (volume.restrict Sh)) := by
    refine ((hgi.mul_prod hhi).norm.const_mul d⁻¹).mono'
      ((PhiK_measurable k).aestronglyMeasurable.mul (hgi.mul_prod hhi).1) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hDm.prod hSm)] with p hp
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_PhiK_le k p).trans ?_) (norm_nonneg _)
    rw [Real.rpow_neg_one, norm_sub_rev]
    exact inv_anti₀ hd (hdist p.2 hp.2 p.1 hp.1)
  have e1 : pair (volume.restrict D) w g = ∫ x in D, ∫ z in Sh, PhiK k (x, z) * (g x * h z) := by
    rw [pair_apply]
    refine integral_congr_ae ?_
    filter_upwards [hw] with x hx
    rw [hx]
    show potF k h x * g x = _
    have e2 : potF k h x = ∫ z in Sh, PhiK k (x, z) * h z := by
      unfold potF
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hhs z hz, mul_zero]).symm
    rw [e2, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show PhiK k (x, z) * h z * g x = PhiK k (x, z) * (g x * h z)
    ring
  rw [e1, integral_integral_swap hint]
  have e3 : ∀ z ∈ Sh, ∫ x in D, PhiK k (x, z) * (g x * h z) =
      h z * pair (volume.restrict D) (L2lift (volume.restrict D) (PhiD k D) (embC z)) g := by
    intro z hz
    rw [pair_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [phi_ae (k := k) hDm hDf hd (hdist z hz)] with x hx
    rw [hx]; ring
  have hF0 : 0 ≤ (volume Sh).toReal * H * F ∨ Sh = ∅ := by
    rcases Sh.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · exact Or.inr h0
    · exact Or.inl (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hH) ((norm_nonneg _).trans (hF x hx)))
  have h5 : ‖∫ z in Sh, ∫ x in D, PhiK k (x, z) * (g x * h z)‖ ≤ H * F * (volume Sh).toReal := by
    refine (norm_setIntegral_le_of_norm_le_const hSf.lt_top fun z hz => ?_)
    rw [e3 z hz, norm_mul]
    exact mul_le_mul (hhb z) (hF z hz) (norm_nonneg _) hH
  refine h5.trans (le_of_eq (by ring))

end Ops

/-- **Bilinear estimate for shell sources**. -/
theorem shell_pair {k : ℝ} (hk : 0 < k) {D : Set E3} (hDm : MeasurableSet D) {R : ℝ} (hR : 0 ≤ R)
    (hD : D ⊆ ball 0 R) {q1 q2 : E3 →ᵇ ℂ} (h1r : ∀ x, (q1 x).im = 0) (h2r : ∀ x, (q2 x).im = 0)
    (h1D : ∀ x, x ∉ D → q1 x = 0) (h2D : ∀ x, x ∉ D → q2 x = 0)
    {Sh : Set E3} (hSm : MeasurableSet Sh) (hSf : volume Sh ≠ ⊤) {d β : ℝ} (hd : 0 < d) (hβ : 0 ≤ β)
    (hdist : ∀ y ∈ Sh, ∀ x ∈ D, d ≤ ‖y - x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v1 v2 : E3 → ℂ) (H1 H2 ε F : ℝ), ContDiff ℝ 2 v1 → ContDiff ℝ 2 v2 →
      tsupport v1 ⊆ ball 0 β → tsupport v2 ⊆ ball 0 β → 0 ≤ H1 → 0 ≤ H2 → 0 ≤ ε →
      (∀ x ∈ Sh, ‖srcF k q1 v1 x‖ ≤ H1) → (∀ x ∉ Sh, ‖srcF k q1 v1 x‖ ≤ ε) →
      (∀ x ∈ Sh, ‖srcF k q2 v2 x‖ ≤ H2) → (∀ x ∉ Sh, ‖srcF k q2 v2 x‖ ≤ ε) →
      (∀ x ∈ Sh, ∀ y ∈ Sh, ‖Wq k hDm hD q1 (embC x) (embC y) - Wq k hDm hD q2 (embC x) (embC y)‖ ≤ F) →
      ‖∫ x in D, (q1 x - q2 x) * (v1 x * v2 x)‖ ≤
        (volume Sh).toReal ^ 2 * (H1 * H2) * F + C * ((H1 + H2 + ε) * ε) := by
  have hDf : volume D ≠ ⊤ := ((measure_mono hD).trans_lt measure_ball_lt_top).ne
  haveI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDf
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set μ := volume.restrict D
  set V := Vc k hDm hD
  set Q1 := Qmul D q1
  set Q2 := Qmul D q2
  have hVc : IsCompactOperator V := Vop_compact_sep _ _ _
  have hU : ∀ q : E3 →ᵇ ℂ, (∀ x, (q x).im = 0) → IsUnit (1 - V * Qmul D q) := fun q hq =>
    isUnit_one_sub_of_injective (hVc.comp_clm (Qmul D q)) fun v hv => injective_b hk hDm hD hq hv
  have hu1 := hU q1 h1r
  have hu2 := hU q2 h2r
  set A1 := Ring.inverse (1 - V * Q1)
  set A2 := Ring.inverse (1 - V * Q2)
  have hVs : ∀ a b, pair μ (V a) b = pair μ a (V b) :=
    Vop_pair_symm μ (PhiK_measurable k) (PhiK_L2_fin k hDm hD) (PhiK_symm k)
  have hQs : ∀ (q : E3 →ᵇ ℂ) (a b), pair μ (Qmul D q a) b = pair μ a (Qmul D q b) := fun q a b =>
    mulOp_pair μ q.continuous.stronglyMeasurable (fun x => q.norm_coe_le_norm x) a b
  set Sx : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := Q1 * A1 - Q2 * A2
  have hSx : ∀ a, Sx a = Q1 (A1 a) - Q2 (A2 a) := fun a => rfl
  have hSs : ∀ a b, pair μ a (Sx b) = pair μ b (Sx a) := by
    intro a b
    rw [hSx, hSx, map_sub, map_sub,
      pairing_symm (pair μ) (pair_symm μ) V Q1 hVs (hQs q1) hu1 b a,
      pairing_symm (pair μ) (pair_symm μ) V Q2 hVs (hQs q2) hu2 b a]
  obtain ⟨Cp, hCp, hpot⟩ := pot_bound hR hβ
  set m0 := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹
  have hm0 : 0 ≤ m0 := by positivity
  set C0 := m0 * Cp
  have hC0 : 0 ≤ C0 := mul_nonneg hm0 hCp
  refine ⟨C0 ^ 2 * ‖Sx‖, by positivity, ?_⟩
  intro v1 v2 H1 H2 ε F hv1 hv2 hs1 hs2 hH1 hH2 hε a1 a2 b1 b2 hF
  -- decomposition of a single `v`
  have key : ∀ (q : E3 →ᵇ ℂ) (v : E3 → ℂ) (H : ℝ), (∀ x, x ∉ D → q x = 0) → IsUnit (1 - V * Qmul D q) →
      ContDiff ℝ 2 v → tsupport v ⊆ ball 0 β → 0 ≤ H → (∀ x ∈ Sh, ‖srcF k q v x‖ ≤ H) →
      (∀ x ∉ Sh, ‖srcF k q v x‖ ≤ ε) →
      ∃ (h : E3 → ℂ) (vL w e : Lp ℂ 2 μ), StronglyMeasurable h ∧ (∀ z, ‖h z‖ ≤ H) ∧ (∀ z, z ∉ Sh → h z = 0) ∧
        (vL : E3 → ℂ) =ᵐ[μ] v ∧ (w : E3 → ℂ) =ᵐ[μ] potF k h ∧ ‖w‖ ≤ C0 * H ∧ ‖e‖ ≤ C0 * ε ∧
        vL = Ring.inverse (1 - V * Qmul D q) (w + e) := by
    intro q v H hqD hu hv hs hH ha hb
    have hsc := srcF_cont (k := k) q.continuous hv
    set f := srcF k q v
    set h := Sh.indicator f
    set e0 := Shᶜ.indicator f
    have hfsm : StronglyMeasurable f := hsc.stronglyMeasurable
    have hhm : StronglyMeasurable h := hfsm.indicator hSm
    have hem : StronglyMeasurable e0 := hfsm.indicator hSm.compl
    have hhb : ∀ z, ‖h z‖ ≤ H := fun z => by
      by_cases hz : z ∈ Sh
      · simp only [h, indicator_of_mem hz]; exact ha z hz
      · simp only [h, indicator_of_notMem hz, norm_zero]; exact hH
    have heb : ∀ z, ‖e0 z‖ ≤ ε := fun z => by
      by_cases hz : z ∈ Sh
      · simp only [e0, indicator_of_notMem (show z ∉ Shᶜ from fun h => h hz), norm_zero]; exact hε
      · simp only [e0, indicator_of_mem (show z ∈ Shᶜ from hz)]; exact hb z hz
    have hhsupp : ∀ z, z ∉ ball (0 : E3) β → h z = 0 := fun z hz => by
      have := srcF_supp (k := k) (q := q) hs hz
      by_cases hz' : z ∈ Sh
      · simp only [h, indicator_of_mem hz']; exact this
      · simp only [h, indicator_of_notMem hz']
    have hesupp : ∀ z, z ∉ ball (0 : E3) β → e0 z = 0 := fun z hz => by
      have := srcF_supp (k := k) (q := q) hs hz
      by_cases hz' : z ∈ Sh
      · simp only [e0, indicator_of_notMem (show z ∉ Shᶜ from fun h => h hz')]
      · simp only [e0, indicator_of_mem (show z ∈ Shᶜ from hz')]; exact this
    have ph := hpot k h H hH hhm.aestronglyMeasurable hhb hhsupp
    have pe := hpot k e0 ε hε hem.aestronglyMeasurable heb hesupp
    have mk : ∀ {g : E3 → ℂ} {G : ℝ}, StronglyMeasurable g → 0 ≤ G →
        (∀ x ∈ ball (0 : E3) R, ‖potF k g x‖ ≤ Cp * G) →
        ∃ w : Lp ℂ 2 μ, (w : E3 → ℂ) =ᵐ[μ] potF k g ∧ ‖w‖ ≤ C0 * G := by
      intro g G hg hG hb'
      have hbae : ∀ᵐ x ∂μ, ‖potF k g x‖ ≤ Cp * G := by
        filter_upwards [ae_restrict_mem hDm] with x hx; exact hb' x (hD hx)
      have hmem : MemLp (potF k g) 2 μ := MemLp.of_bound (potF_meas k hg).aestronglyMeasurable _ hbae
      refine ⟨hmem.toLp _, hmem.coeFn_toLp, ?_⟩
      refine (Lp.norm_le_of_ae_bound (mul_nonneg hCp hG) (by
        filter_upwards [hbae, hmem.coeFn_toLp] with x h1 h2; rw [h2]; exact h1)).trans (le_of_eq ?_)
      simp only [C0, m0]; ring
    obtain ⟨w, hwae, hwn⟩ := mk hhm hH fun x hx => (ph x hx).2
    obtain ⟨e, heae, hen⟩ := mk hem hε fun x hx => (pe x hx).2
    have hvc : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E3) β) ((subset_tsupport v).trans (hs.trans ball_subset_closedBall))
    obtain ⟨Bv, hBv⟩ := hvc.exists_bound_of_continuous hv.continuous
    have hvm : MemLp v 2 μ := MemLp.of_bound hv.continuous.aestronglyMeasurable Bv (Eventually.of_forall hBv)
    set vL := hvm.toLp v
    refine ⟨h, vL, w, e, hhm, hhb, fun z hz => indicator_of_notMem hz _, hvm.coeFn_toLp, hwae, hwn, hen, ?_⟩
    -- the equation
    have heq : vL - V (Qmul D q vL) = w + e := by
      refine Lp.ext ?_
      have hQ : (Qmul D q vL : E3 → ℂ) =ᵐ[μ] fun x => q x * vL x :=
        mulOp_ae μ q.continuous.stronglyMeasurable (fun x => q.norm_coe_le_norm x) vL
      filter_upwards [Lp.coeFn_sub vL (V (Qmul D q vL)), Lp.coeFn_add w e, hwae, heae, hvm.coeFn_toLp,
        Vop_apply_ae μ (PhiK_measurable k) (PhiK_L2_fin k hDm hD) (Qmul D q vL), ae_restrict_mem hDm]
        with x c1 c2 c3 c4 c5 c6 hxD
      rw [c1, c2, Pi.sub_apply, Pi.add_apply, c3, c4, c5]
      have c7 : (V (Qmul D q vL) : E3 → ℂ) x = ∫ z, PhiK k (x, z) * (q z * v z) := by
        refine Eq.trans c6 ?_
        unfold Vfun
        have : ∫ z, PhiK k (x, z) * (Qmul D q vL : E3 → ℂ) z ∂μ = ∫ z in D, PhiK k (x, z) * (q z * v z) := by
          refine integral_congr_ae ?_
          filter_upwards [hQ, hvm.coeFn_toLp] with z g1 g2
          rw [g1, g2]
        rw [this]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hqD z hz]; ring
      rw [c7]
      have hxR := hD hxD
      have hrep := rep_v (k := k) (q := q) hv hvc x
      have i1 : Integrable fun z => PhiK k (x, z) * (q z * v z) := by
        have hqv : ∀ z, z ∉ ball (0 : E3) β → q z * v z = 0 := fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h), mul_zero]
        exact (hpot k (fun z => q z * v z) (‖q‖ * |Bv|) (by positivity)
          (q.continuous.mul hv.continuous).aestronglyMeasurable (fun z => by
            rw [norm_mul]; exact mul_le_mul (q.norm_coe_le_norm z) ((hBv z).trans (le_abs_self _))
              (norm_nonneg _) (norm_nonneg _)) hqv x hxR).1
      have i2 := (ph x hxR).1
      have i3 := (pe x hxR).1
      have e5 : ∀ z, PhiK k (x, z) * (q z * v z + srcF k q v z) =
          PhiK k (x, z) * (q z * v z) + (PhiK k (x, z) * h z + PhiK k (x, z) * e0 z) := by
        intro z
        have : srcF k q v z = h z + e0 z := by
          simp only [h, e0]
          exact (congrFun (indicator_self_add_compl Sh f) z).symm
        rw [this]; ring
      have hrep2 : v x = (∫ z, PhiK k (x, z) * (q z * v z)) + (potF k h x + potF k e0 x) := by
        rw [hrep]; unfold potF
        simp_rw [e5]
        have i4 : Integrable fun z => PhiK k (x, z) * h z + PhiK k (x, z) * e0 z := i2.add i3
        rw [integral_add i1 i4, integral_add i2 i3]
      rw [hrep2]; ring
    have h9 : (1 - V * Qmul D q) vL = w + e := heq
    have h10 := congrArg (fun S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => S vL) (Ring.inverse_mul_cancel _ hu)
    rw [← h9]; exact h10.symm
  obtain ⟨h1, L1, w1, e1, m1, n1, z1, ae1, wae1, wn1, en1, eq1⟩ := key q1 v1 H1 h1D hu1 hv1 hs1 hH1 a1 a2
  obtain ⟨h2, L2, w2, e2, m2, n2, z2, ae2, wae2, wn2, en2, eq2⟩ := key q2 v2 H2 h2D hu2 hv2 hs2 hH2 b1 b2
  have hmain : ∫ x in D, (q1 x - q2 x) * (v1 x * v2 x) = pair μ (w1 + e1) (Sx (w2 + e2)) := by
    rw [hSx, res_identity (pair μ) hVs (hQs q1) hu1 hu2 (w1 + e1) (w2 + e2)]
    have r1 : Ring.inverse (1 - V * Q1) (w1 + e1) = L1 := eq1.symm
    have r2 : Ring.inverse (1 - V * Q2) (w2 + e2) = L2 := eq2.symm
    rw [r1, r2, pair_apply]
    refine integral_congr_ae ?_
    filter_upwards [ae1, ae2, Lp.coeFn_sub (Q1 L2) (Q2 L2),
      mulOp_ae μ q1.continuous.stronglyMeasurable (fun x => q1.norm_coe_le_norm x) L2,
      mulOp_ae μ q2.continuous.stronglyMeasurable (fun x => q2.norm_coe_le_norm x) L2] with x c1 c2 c3 c4 c5
    have c4' : (Q1 L2 : E3 → ℂ) x = q1 x * L2 x := c4
    have c5' : (Q2 L2 : E3 → ℂ) x = q2 x * L2 x := c5
    rw [c3, Pi.sub_apply, c4', c5', c1, c2]; ring
  -- the main term
  have hφ : ∀ x ∈ Sh, ∀ y ∈ Sh, ‖pair μ (L2lift μ (PhiD k D) (embC x)) (Sx (L2lift μ (PhiD k D) (embC y)))‖ ≤ F := by
    intro x hx y hy
    rw [hSx, map_sub]; exact hF x hx y hy
  have hP2 : ∀ x ∈ Sh, ‖pair μ (L2lift μ (PhiD k D) (embC x)) (Sx w2)‖ ≤ (volume Sh).toReal * H2 * F := by
    intro x hx
    rw [hSs]
    exact pot_pair hDm hD hk hSm hSf hd hdist m2 hH2 n2 z2 w2 _ wae2 fun y hy => hφ y hy x hx
  have hP1 := pot_pair hDm hD hk hSm hSf hd hdist m1 hH1 n1 z1 w1 (Sx w2) wae1 hP2
  have nb : ∀ a b, ‖pair μ a (Sx b)‖ ≤ ‖Sx‖ * (‖a‖ * ‖b‖) := by
    intro a b
    have c1 : ‖pair μ a (Sx b)‖ ≤ ‖a‖ * ‖Sx b‖ := norm_pair_le μ a (Sx b)
    have c2 := Sx.le_opNorm b
    calc _ ≤ ‖a‖ * (‖Sx‖ * ‖b‖) := c1.trans (mul_le_mul_of_nonneg_left c2 (norm_nonneg _))
      _ = _ := by ring
  have hsplit : pair μ (w1 + e1) (Sx (w2 + e2)) =
      pair μ w1 (Sx w2) + (pair μ w1 (Sx e2) + (pair μ e1 (Sx w2) + pair μ e1 (Sx e2))) := by
    rw [map_add Sx, map_add (pair μ), ContinuousLinearMap.add_apply, map_add, map_add]; ring
  rw [hmain, hsplit]
  have t1 : ‖pair μ w1 (Sx e2)‖ ≤ ‖Sx‖ * ((C0 * H1) * (C0 * ε)) := (nb _ _).trans (by gcongr)
  have t2 : ‖pair μ e1 (Sx w2)‖ ≤ ‖Sx‖ * ((C0 * ε) * (C0 * H2)) := (nb _ _).trans (by gcongr)
  have t3 : ‖pair μ e1 (Sx e2)‖ ≤ ‖Sx‖ * ((C0 * ε) * (C0 * ε)) := (nb _ _).trans (by gcongr)
  have t4 := norm_add_le (pair μ w1 (Sx w2)) (pair μ w1 (Sx e2) + (pair μ e1 (Sx w2) + pair μ e1 (Sx e2)))
  have t5 := norm_add_le (pair μ w1 (Sx e2)) (pair μ e1 (Sx w2) + pair μ e1 (Sx e2))
  have t6 := norm_add_le (pair μ e1 (Sx w2)) (pair μ e1 (Sx e2))
  have t7 : (volume Sh).toReal * H1 * ((volume Sh).toReal * H2 * F) = (volume Sh).toReal ^ 2 * (H1 * H2) * F := by ring
  have t8 : ‖Sx‖ * ((C0 * H1) * (C0 * ε)) + (‖Sx‖ * ((C0 * ε) * (C0 * H2)) + ‖Sx‖ * ((C0 * ε) * (C0 * ε))) =
      C0 ^ 2 * ‖Sx‖ * ((H1 + H2 + ε) * ε) := by ring
  linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.shell_pair
