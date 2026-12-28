import PaperVerify.IM8SmpInterp
import PaperVerify.IM8Select
import PaperVerify.IM8Distinct
import PaperVerify.IM8PatchFull

/-!
# th:sample, Step 1: designs on an arbitrary observation set

* `pick_all`: successive choice of distinct points in small neighborhoods of the nodes;
* `des_box`: an `m`-point design on a compact set `K'` in a coordinate box;
* **`Setup.design`**: `U` of positive measure ⇒ there is a compact `K_U ⊆ U` with `σ²(K_U) > 0` such that for
  `2(2N⁴+1) ≤ m` there are `m` distinct points `Z` in `K_U` with
  `∫_{K_U}H² ≤ C(m⁻¹Σ_Z H² + 4^{−N})`, uniformly in `q₁, q₂`.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal ComplexConjugate

namespace PaperVerify.IM8

theorem pick_all {α ι : Type*} [MeasurableSpace α] [DecidableEq α] [DecidableEq ι] (μ : Measure α)
    [NullSingletonClass μ] (S : ι → Set α) (hS : ∀ j, 0 < μ (S j)) (k : ι → ℕ) (s : Finset ι) :
    ∃ pts : ι → Finset α, (∀ j ∈ s, (pts j).card = k j ∧ (pts j : Set α) ⊆ S j) ∧ (∀ j ∉ s, pts j = ∅) ∧
      Set.PairwiseDisjoint (Set.univ : Set ι) pts := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp, fun _ _ _ _ _ => by simp [Function.onFun]⟩
  | insert a s ha ih =>
    obtain ⟨pts, h1, h2, h3⟩ := ih
    obtain ⟨T, t1, t2, t3⟩ := exists_finset_avoid μ (hS a) (s.biUnion pts) (k a)
    refine ⟨Function.update pts a T, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · by_cases hja : j = a
      · subst hja; rw [Function.update_self]; exact ⟨t1, t2⟩
      · rw [Function.update_of_ne hja]; exact h1 j ((Finset.mem_insert.mp hj).resolve_left hja)
    · have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a s)
      rw [Function.update_of_ne hja]; exact h2 j fun h => hj (Finset.mem_insert_of_mem h)
    · have hT : ∀ j, j ≠ a → Disjoint T (pts j) := fun j hj => by
        by_cases hjs : j ∈ s
        · exact t3.mono_right (Finset.subset_biUnion_of_mem pts hjs)
        · rw [h2 j hjs]; exact Finset.disjoint_empty_right _
      intro i _ j _ hij
      show Disjoint (Function.update pts a T i) (Function.update pts a T j)
      by_cases hia : i = a
      · subst hia
        rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]; exact hT j (Ne.symm hij)
      · by_cases hja : j = a
        · subst hja
          rw [Function.update_self, Function.update_of_ne hij]; exact (hT i hij).symm
        · rw [Function.update_of_ne hia, Function.update_of_ne hja]; exact h3 (mem_univ i) (mem_univ j) hij

theorem des_box {ρ : ℝ} (hρ : 0 < ρ) {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) (hKρ : ∀ u ∈ K, ‖u‖ ≤ ρ / 4)
    (hKv : 0 < volume K) (N m : ℕ) (hm : 2 * (2 * N ^ 4 + 1) ≤ m) :
    ∃ Z : Finset (Fin 4 → ℝ), Z.card = m ∧ (Z : Set (Fin 4 → ℝ)) ⊆ K ∧
      ∀ (Λ : ℝ) (F : (Fin 4 → ℂ) → ℂ) (h : (Fin 4 → ℝ) → ℝ), DifferentiableOn ℂ F (ball 0 (5 * ρ)) →
        (∀ z ∈ ball (0 : Fin 4 → ℂ) (5 * ρ), ‖F z‖ ≤ Λ) → (∀ u ∈ K, ((h u : ℝ) : ℂ) = F (cpx u)) →
        (∀ u, 0 ≤ h u) → AEMeasurable h (volume.restrict K) →
        ∫⁻ u in K, ENNReal.ofReal (h u) ≤ ENNReal.ofReal ((volume K).toReal *
          (2 / m * ∑ z ∈ Z, h z + (Λ / ρ + 120 * Λ) * (1 / 4) ^ N)) := by
  classical
  set μ := (volume : Measure (Fin 4 → ℝ)).restrict K
  have hKf : volume K ≠ ⊤ := hK.measure_lt_top.ne
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hKf
  set V := (volume K).toReal
  have hV : 0 < V := ENNReal.toReal_pos hKv.ne' hKf
  set ν : Measure (Fin 4 → ℝ) := (volume K)⁻¹ • μ
  haveI : IsProbabilityMeasure ν := ⟨by
    simp only [ν, μ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hKv.ne' hKf⟩
  set K1 := K ∩ μ.support
  have hK1 : IsCompact K1 := hK.inter_right Measure.isClosed_support
  have haeμ : ∀ᵐ x ∂μ, x ∈ K1 :=
    (ae_restrict_mem hK.measurableSet).and Measure.support_mem_ae
  have hae : ∀ᵐ x ∂ν, x ∈ K1 := 
    (Measure.smul_absolutelyContinuous (c := (volume K)⁻¹) (μ := μ)).ae_le haeμ
  obtain ⟨ι, hι, z, w, c1, c2, c3, c4, c5⟩ := cub_holo hρ N ν hK1 (fun u hu => hKρ u hu.1) hae
  set η : ℝ := (1 / 4) ^ N
  have hη : 0 < η := by positivity
  set k : ι → ℕ := fun j => ⌈(m : ℝ) * w j / 2⌉₊
  have hSpos : ∀ j, 0 < μ (ball (z j) η) := fun j =>
    (Measure.mem_support_iff_forall (z j)).mp (c2 j).2 _ (ball_mem_nhds _ hη)
  have hSK : ∀ j, 0 < volume (K ∩ ball (z j) η) := fun j => by
    have := hSpos j
    rwa [Measure.restrict_apply measurableSet_ball, inter_comm] at this
  obtain ⟨pts, p1, -, p3⟩ := pick_all (volume : Measure (Fin 4 → ℝ)) (fun j => K ∩ ball (z j) η) hSK k Finset.univ
  set Z0 := Finset.univ.biUnion pts
  have hm0 : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hZ0 : Z0.card ≤ m := by
    have h1 : Z0.card = ∑ j, k j := by
      rw [Finset.card_biUnion fun i _ j _ hij => p3 (mem_univ i) (mem_univ j) hij]
      exact Finset.sum_congr rfl fun j _ => (p1 j (Finset.mem_univ j)).1
    have h2 := rounding_count m w (fun j => (c3 j).le) c4
    have h3 : (Fintype.card ι : ℝ) ≤ m / 2 := by
      have h4 : 2 * Fintype.card ι ≤ m := le_trans (by omega) hm
      have h5 : (2 : ℝ) * Fintype.card ι ≤ m := by exact_mod_cast h4
      linarith
    have h6 : ((∑ j, k j : ℕ) : ℝ) ≤ m := by push_cast; linarith
    rw [h1]; exact_mod_cast h6
  obtain ⟨T, t1, t2, t3⟩ := exists_finset_avoid (volume : Measure (Fin 4 → ℝ)) hKv Z0 (m - Z0.card)
  refine ⟨Z0 ∪ T, ?_, ?_, fun Λ F h hF hb hh hh0 hhm => ?_⟩
  · rw [Finset.card_union_of_disjoint t3.symm, t1]; omega
  · intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
      exact ((p1 j (Finset.mem_univ j)).2 hj).1
    · exact t2 h
  · have hcard : (Z0 ∪ T).card = m := by rw [Finset.card_union_of_disjoint t3.symm, t1]; omega
    have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hb 0 (mem_ball_self (by positivity)))
    have hhν : AEMeasurable h ν := hhm.smul_measure _
    have h1 := c5 Λ F h hF hb (fun u hu => hh u hu.1) hhν.aestronglyMeasurable
    have h2 := select_bound hm0 w (fun j => h (z j)) (fun j => hh0 _) h hh0 (η := Λ / (2 * ρ) * η) (by positivity)
      pts (fun j => (p1 j (Finset.mem_univ j)).1) p3 (Z0 ∪ T)
      (fun j => (Finset.subset_biUnion_of_mem pts (Finset.mem_univ j)).trans Finset.subset_union_left) hcard.le
      (fun j y hy => by
        have hy1 := (p1 j (Finset.mem_univ j)).2 hy
        have hzK := (c2 j).1
        have h3 := holo_lip2 hρ hF hb (y := cpx y) (z := cpx (z j))
          (by rw [cpx_norm]; linarith [hKρ y hy1.1]) (by rw [cpx_norm]; linarith [hKρ _ hzK])
        have e : cpx (z j) - cpx y = cpx (z j - y) := by funext i; simp [cpx]
        rw [← hh _ hzK, ← hh y hy1.1, ← Complex.ofReal_sub, Complex.norm_real, e, cpx_norm] at h3
        have h4 : ‖z j - y‖ ≤ η := by
          have := mem_ball.mp hy1.2; rw [dist_comm, dist_eq_norm] at this; exact this.le
        have h5 : Λ / (2 * ρ) * ‖z j - y‖ ≤ Λ / (2 * ρ) * η := mul_le_mul_of_nonneg_left h4 (by positivity)
        have h6 := (le_abs_self _).trans (h3.trans h5)
        linarith)
    have hKmain : ∫ u, h u ∂ν ≤ 2 / m * ∑ z ∈ Z0 ∪ T, h z + (Λ / ρ + 120 * Λ) * (1 / 4) ^ N := by
      have e1 : 2 * (Λ / (2 * ρ) * η) = Λ / ρ * η := by field_simp
      have e2 : (Λ / ρ + 120 * Λ) * (1 / 4) ^ N = Λ / ρ * η + 120 * Λ * η := by ring
      rw [e2]; rw [e1] at h2; linarith
    -- back to Lebesgue measure
    have hhi : Integrable h ν := by
      refine (integrable_const Λ).mono' hhν.aestronglyMeasurable (hae.mono fun u hu => ?_)
      have := hb (cpx u) (by rw [mem_ball_zero_iff, cpx_norm]; linarith [hKρ u hu.1])
      rwa [← hh u hu.1, Complex.norm_real] at this
    have h7 : ∫⁻ u, ENNReal.ofReal (h u) ∂ν = ENNReal.ofReal (∫ u, h u ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall hh0)).symm
    have h8 : ∫⁻ u in K, ENNReal.ofReal (h u) = volume K * ∫⁻ u, ENNReal.ofReal (h u) ∂ν := by
      simp only [ν]
      rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hKv.ne' hKf, one_mul]
    rw [h8, h7, ← ENNReal.ofReal_toReal hKf, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hKmain hV.le)

theorem sharp4_real (f : (Fin 4 → ℂ) → ℂ) (u : Fin 4 → ℝ) :
    f (cpx u) * sharp4 f (cpx u) = ((‖f (cpx u)‖ ^ 2 : ℝ) : ℂ) := by
  unfold sharp4; rw [cj_cpx, Complex.mul_conj, Complex.normSq_eq_norm_sq]

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- **Design on an arbitrary observation set**. -/
theorem design (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σ.prod σ) U) :
    ∃ KU : Set (S.Γ × S.Γ), IsCompact KU ∧ KU ⊆ U ∧ 0 < (σ.prod σ) KU ∧ ∃ C0 B : ℝ, 0 ≤ C0 ∧ 0 ≤ B ∧
      (∀ q : S.KK, ∀ x ∈ KU, ‖S.GΓ q x‖ ≤ B) ∧
      ∀ N m : ℕ, 2 * (2 * N ^ 4 + 1) ≤ m → ∃ Z : Finset (S.Γ × S.Γ), Z.card = m ∧ (Z : Set (S.Γ × S.Γ)) ⊆ KU ∧
        ∀ q1 q2 : S.KK, ∫⁻ x in KU, ENNReal.ofReal (S.Hfun q1 q2 x ^ 2) ∂(σ.prod σ) ≤
          ENNReal.ofReal (C0 * ((m : ℝ)⁻¹ * ∑ z ∈ Z, S.Hfun q1 q2 z ^ 2 + (1 / 4) ^ N)) := by
  classical
  haveI hσf : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  haveI : CompactSpace S.Γ := isCompact_iff_compactSpace.mp S.hΓ.compact
  set mm := σ.prod σ
  obtain ⟨⟨x1, x2⟩, hxU, hxs⟩ : ∃ x ∈ U, x ∈ (mm.restrict U).support := by
    have h1 : 0 < (mm.restrict U) U := by rwa [Measure.restrict_apply_self]
    obtain ⟨x, h2, h3⟩ := Measure.nonempty_inter_support_of_pos h1
    exact ⟨x, h2, h3⟩
  have hx := hUX hxU
  obtain ⟨c1⟩ := S.hΓ.chart x1 x1.2
  obtain ⟨c2⟩ := S.hΓ.chart x2 x2.2
  obtain ⟨r, hr, r1, r2, Λ, hΛ, f, hd, hb, hv, hG⟩ :=
    S.H_pull c1 c2 x1.2 x2.2 fun h => hx (Subtype.ext h)
  obtain ⟨s1, hs1, -, C1, hC1, d1⟩ := hσ x1 x1.2 c1
  obtain ⟨s2, hs2, -, C2, hC2, d2⟩ := hσ x2 x2.2 c2
  set ρ := min r (min s1 s2) / 5
  have hρ : 0 < ρ := by have := lt_min hr (lt_min hs1 hs2); positivity
  have l1 : 5 * ρ ≤ r := by simp only [ρ]; linarith [min_le_left r (min s1 s2)]
  have l2 : 5 * ρ ≤ s1 := by simp only [ρ]; linarith [(min_le_right r (min s1 s2)).trans (min_le_left _ _)]
  have l3 : 5 * ρ ≤ s2 := by simp only [ρ]; linarith [(min_le_right r (min s1 s2)).trans (min_le_right _ _)]
  set ψ := psi c1 c2 x1.2 x2.2
  have hρ4 : 0 < ρ / 4 := by positivity
  have k1 : ρ / 4 ≤ c1.r := by linarith
  have k2 : ρ / 4 ≤ c2.r := by linarith
  have hNo : IsOpen (ψ '' ball 0 (ρ / 4)) := psi_open c1 c2 _ _ hρ4 k1 k2
  have hNx : (x1, x2) ∈ ψ '' ball 0 (ρ / 4) := ⟨0, mem_ball_self hρ4, psi_zero c1 c2 _ _⟩
  have hpos : 0 < mm (U ∩ ψ '' ball 0 (ρ / 4)) := by
    have h1 := (Measure.mem_support_iff_forall _).mp hxs _ (hNo.mem_nhds hNx)
    rwa [Measure.restrict_apply hNo.measurableSet, inter_comm] at h1
  obtain ⟨KU, hKU, hKUc, hKUp⟩ := (hU.inter hNo.measurableSet).exists_lt_isCompact hpos
  have hψc : ContinuousOn ψ (ball 0 r) := psi_cont c1 c2 _ _ hr r1 r2
  have hcb : closedBall (0 : Fin 4 → ℝ) (ρ / 4) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  set K' := closedBall (0 : Fin 4 → ℝ) (ρ / 4) ∩ ψ ⁻¹' KU
  have hK' : IsCompact K' := (isCompact_closedBall _ _).of_isClosed_subset
    ((hψc.mono hcb).preimage_isClosed_of_isClosed isClosed_closedBall hKUc.isClosed) inter_subset_left
  have hK'ρ : ∀ u ∈ K', ‖u‖ ≤ ρ / 4 := fun u hu => mem_closedBall_zero_iff.mp hu.1
  -- density
  have b1 : ball (0 : Fin 2 → ℝ) (ρ / 4) ⊆ ball 0 s1 := ball_subset_ball (by linarith)
  have b2 : ball (0 : Fin 2 → ℝ) (ρ / 4) ⊆ ball 0 s2 := ball_subset_ball (by linarith)
  have hKs : KU ⊆ (c1.phiS x1.2 '' ball 0 (ρ / 4)) ×ˢ (c2.phiS x2.2 '' ball 0 (ρ / 4)) := by
    rw [← psi_image c1 c2 x1.2 x2.2 hρ4]; exact fun x hx => (hKU hx).2
  have hdens : ∀ P ⊆ KU, MeasurableSet P → mm P ≤ C1 * C2 * volume (K' ∩ ψ ⁻¹' P) := by
    intro P hP hPm
    have h1 := prod_dens (σ := σ) hρ4 ((c1.phiS_cont x1.2).mono (ball_subset_ball k1))
      ((c2.phiS_cont x2.2).mono (ball_subset_ball k2)) hC2 (fun B hB => d1 B (hB.trans b1))
      (fun B hB => d2 B (hB.trans b2)) hPm (hP.trans hKs)
    refine h1.trans (mul_le_mul_right (measure_mono fun u hu => ?_) _)
    exact ⟨⟨ball_subset_closedBall hu.1, hP hu.2⟩, hu.2⟩
  have hCf : C1 * C2 ≠ ⊤ := ENNReal.mul_ne_top hC1 hC2
  have hK'v : 0 < volume K' := by
    have h1 := hKUp.trans_le (hdens KU le_rfl hKUc.measurableSet)
    by_contra h0
    have h2 : volume (K' ∩ ψ ⁻¹' KU) = 0 := le_antisymm
      ((measure_mono inter_subset_left).trans (not_lt.mp h0)) bot_le
    rw [h2, mul_zero] at h1; exact lt_irrefl _ h1
  have hψm : AEMeasurable ψ (volume.restrict K') :=
    (hψc.mono (fun u (hu : u ∈ K') => hcb hu.1)).aemeasurable hK'.measurableSet
  have hmeas : mm.restrict KU ≤ (C1 * C2) • Measure.map ψ (volume.restrict K') := by
    refine Measure.le_iff.mpr fun P hP => ?_
    rw [Measure.restrict_apply hP, Measure.smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hψm hP,
      Measure.restrict_apply' hK'.measurableSet]
    refine (hdens _ inter_subset_right (hP.inter hKUc.measurableSet)).trans (mul_le_mul_right (measure_mono ?_) _)
    exact fun u hu => ⟨hu.2.1, hu.1⟩
  set V := (volume K').toReal
  set A := (C1 * C2).toReal
  set C := A * V * (2 + (Λ ^ 2 / ρ + 120 * Λ ^ 2))
  refine ⟨KU, hKUc, fun x hx => (hKU hx).1, hKUp, C, Λ, by positivity, hΛ.le, fun q x hx => ?_, fun N m hNm => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (hKU hx).2
    exact hG q u (ball_subset_ball (by linarith) hu)
  obtain ⟨Z, z1, z2, z3⟩ := des_box hρ hK' hK'ρ hK'v N m hNm
  have hinj : InjOn ψ (Z : Set (Fin 4 → ℝ)) := by
    intro u hu v hv huv
    have hu' := (sp_ball hr u).mp (hcb (z2 hu).1)
    have hv' := (sp_ball hr v).mp (hcb (z2 hv).1)
    have e1 : c1.phiS x1.2 (sp1 u) = c1.phiS x1.2 (sp1 v) := congrArg Prod.fst huv
    have e2 : c2.phiS x2.2 (sp2 u) = c2.phiS x2.2 (sp2 v) := congrArg Prod.snd huv
    have g1 := c1.phiS_inj x1.2 (ball_subset_ball r1 hu'.1) (ball_subset_ball r1 hv'.1) e1
    have g2 := c2.phiS_inj x2.2 (ball_subset_ball r2 hu'.2) (ball_subset_ball r2 hv'.2) e2
    funext i
    fin_cases i
    · exact congrFun g1 0
    · exact congrFun g1 1
    · exact congrFun g2 0
    · exact congrFun g2 1
  refine ⟨Z.image ψ, by rw [Finset.card_image_of_injOn hinj, z1], fun x hx => ?_, fun q1 q2 => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact (z2 hu).2
  have hHm : Measurable fun x => S.Hfun q1 q2 x ^ 2 :=
    (((S.GΓ_meas q1).norm.pow_const 2).sub ((S.GΓ_meas q2).norm.pow_const 2)).pow_const 2
  have h5r : ball (0 : Fin 4 → ℂ) (5 * ρ) ⊆ ball 0 r := ball_subset_ball l1
  have h1 := z3 (Λ ^ 2) (fun z => f q1 q2 z * sharp4 (f q1 q2) z) (fun u => S.Hfun q1 q2 (ψ u) ^ 2)
    (((hd q1 q2).mul (sharp4_diff hr (hd q1 q2))).mono h5r)
    (fun z hz => by
      have a1 := hb q1 q2 z (h5r hz)
      have a2 : ‖sharp4 (f q1 q2) z‖ ≤ Λ := by
        unfold sharp4; rw [RCLike.norm_conj]; exact hb q1 q2 _ (cj_ball hr (h5r hz))
      rw [norm_mul, sq]; exact mul_le_mul a1 a2 (norm_nonneg _) hΛ.le)
    (fun u hu => by
      show _ = f q1 q2 (cpx u) * sharp4 (f q1 q2) (cpx u)
      rw [sharp4_real, hv q1 q2 u (hcb hu.1), sq_abs])
    (fun u => sq_nonneg _) (hHm.comp_aemeasurable hψm)
  have h2 : ∫⁻ x in KU, ENNReal.ofReal (S.Hfun q1 q2 x ^ 2) ∂mm ≤
      C1 * C2 * ∫⁻ u in K', ENNReal.ofReal (S.Hfun q1 q2 (ψ u) ^ 2) := by
    refine (lintegral_mono' hmeas le_rfl).trans (le_of_eq ?_)
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map' hHm.ennreal_ofReal.aemeasurable hψm]
  have hsum : ∑ z ∈ Z.image ψ, S.Hfun q1 q2 z ^ 2 = ∑ u ∈ Z, S.Hfun q1 q2 (ψ u) ^ 2 :=
    Finset.sum_image hinj
  refine h2.trans ((mul_le_mul_right h1 _).trans ?_)
  rw [hsum, ← ENNReal.ofReal_toReal hCf, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  set X := (m : ℝ)⁻¹ * ∑ u ∈ Z, S.Hfun q1 q2 (ψ u) ^ 2
  have hX : 0 ≤ X := mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => sq_nonneg _)
  have e : 2 / (m : ℝ) * ∑ u ∈ Z, S.Hfun q1 q2 (ψ u) ^ 2 = 2 * X := by simp only [X]; ring
  rw [e]
  have hη : (0 : ℝ) < (1 / 4) ^ N := by positivity
  set D := Λ ^ 2 / ρ + 120 * Λ ^ 2
  have hD : 0 ≤ D := by positivity
  have hAV : 0 ≤ A * V := by positivity
  calc A * (V * (2 * X + D * (1 / 4) ^ N)) = A * V * (2 * X + D * (1 / 4) ^ N) := by ring
    _ ≤ A * V * ((2 + D) * (X + (1 / 4) ^ N)) := by
        refine mul_le_mul_of_nonneg_left ?_ hAV
        nlinarith [mul_nonneg hD hX]
    _ = C * (X + (1 / 4) ^ N) := by simp only [C]; ring

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.des_box
#print axioms PaperVerify.IM8.Setup.design
