import PaperVerify.IM8SmpUpper
import PaperVerify.IM8Tensor

/-!
# th:sample, Step 2: product designs

If `U` contains an open patch `V` of positive measure, then for `m = n⁴` one can take all pairs of `n²` sources
and `n²` receivers, with nodes on a Chebyshev tensor grid.
* `pi_mono'`, `leb_le_T`: Lebesgue measure on `[−1,1]^4` is `≤ measureT^{⊗4}` (density `1/√(1−u²) ≥ 1`);
* `grid_box`: the quadrature inequality on a box;
* **`Setup.prod_design`**, **`Setup.smp_prod`**.
-/

open MeasureTheory Metric Set Filter Polynomial.Chebyshev
open scoped Real Topology ENNReal Pointwise

namespace PaperVerify.IM8

theorem pi_mono' {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) : ∀ n : ℕ,
    (Measure.pi fun _ : Fin n => μ) ≤ Measure.pi fun _ : Fin n => ν := by
  intro n
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    have a1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm.map_eq
    have a2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm.map_eq
    rw [← a1, ← a2]
    exact Measure.map_mono (Measure.prod_mono h ih) (MeasurableEquiv.measurable _)

theorem leb_le_T : (volume : Measure ℝ).restrict (Icc (-1) 1) ≤ measureT := by
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (α := ℝ) (a := -1) (b := 1)), measureT]
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, withDensity_apply _ (hs.inter measurableSet_Ioc)]
  have h1 : volume (s ∩ Ioc (-1 : ℝ) 1) = volume (s ∩ Ioo (-1 : ℝ) 1) := by
    rw [← Measure.restrict_apply hs, ← Measure.restrict_apply hs, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [h1]
  refine le_trans ?_ (lintegral_mono_set (inter_subset_inter_right s Ioo_subset_Ioc_self))
  calc volume (s ∩ Ioo (-1 : ℝ) 1) = ∫⁻ _ in s ∩ Ioo (-1 : ℝ) 1, 1 := by rw [setLIntegral_const, one_mul]
    _ ≤ _ := by
        refine setLIntegral_mono' (hs.inter measurableSet_Ioo) fun x hx => ?_
        have hx2 := hx.2
        have p1 : 0 < 1 - x ^ 2 := by nlinarith [hx2.1, hx2.2]
        have p2 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
        have h2 : (1 : ℝ) ≤ Real.sqrt (1 - x ^ 2)⁻¹ := Real.one_le_sqrt.mpr ((one_le_inv₀ p1).mpr p2)
        rw [ENNReal.one_le_coe_iff]
        exact_mod_cast h2

theorem icc_ball : closedBall (0 : Fin 4 → ℝ) 1 = Set.pi univ fun _ => Icc (-1 : ℝ) 1 := by
  ext u
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Set.mem_univ_pi]
  exact forall_congr' fun i => by rw [Real.norm_eq_abs, abs_le, mem_Icc]

/-- The 4-dimensional Chebyshev measure. -/
noncomputable def T4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ => measureT

instance : IsFiniteMeasure T4 := by unfold T4; infer_instance

theorem leb4_le : (volume : Measure (Fin 4 → ℝ)).restrict (closedBall 0 1) ≤ T4 := by
  rw [icc_ball, volume_pi, Measure.restrict_pi_pi]
  exact pi_mono' leb_le_T 4

theorem T4_ae : ∀ᵐ u ∂T4, u ∈ closedBall (0 : Fin 4 → ℝ) 1 := by
  have h1 : ∀ᵐ x ∂measureT, x ∈ Icc (-1 : ℝ) 1 := by
    unfold measureT
    exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx => Ioc_subset_Icc_self hx
  have h2 : ∀ i : Fin 4, ∀ᵐ u ∂T4, u i ∈ Icc (-1 : ℝ) 1 := fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 4 => measureT) (i := i)).eventually h1
  filter_upwards [ae_all_iff.mpr h2] with u hu
  rw [icc_ball, Set.mem_univ_pi]; exact hu

theorem cheb_mem (n : ℕ) (j : Fin n) : ‖chebNode n j‖ ≤ 1 := by
  rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _

/-- One dimension: the quadrature is exact for `ℓ_k(r·)`. -/
theorem ell_gauss {n : ℕ} (hn : n ≠ 0) (ρ r : ℝ) (k : Fin n) :
    ∫ x, ell ρ n k ((r * x : ℝ) : ℂ) ∂measureT = (π / n : ℝ) * ∑ j : Fin n, ell ρ n k ((r * chebNode n j : ℝ) : ℂ) := by
  have hm : ∀ i ∈ Finset.range n, ∫ x : ℝ, ((x : ℂ)) ^ i ∂measureT = (π / n : ℝ) * ∑ j : Fin n, ((chebNode n j : ℝ) : ℂ) ^ i := by
    intro i hi
    have h1 := integral_eq_sumZeroes (P := Polynomial.X ^ i) hn (by
      rw [Polynomial.degree_X_pow]
      have := Finset.mem_range.mp hi
      exact_mod_cast (by omega : i < 2 * n))
    rw [sumZeroes_eq_fin] at h1
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h1
    have h2 : ∫ x : ℝ, ((x : ℂ)) ^ i ∂measureT = ((∫ x : ℝ, x ^ i ∂measureT : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; simp
    rw [h2, h1]; push_cast; rfl
  have hint : ∀ i, Integrable (fun x : ℝ => ((x : ℂ)) ^ i) measureT := fun i => by
    have h1 := (integrable_measureT (f := fun x => x ^ i) (by fun_prop)).ofReal (𝕜 := ℂ)
    simpa using h1
  have e : ∀ x : ℝ, ell ρ n k ((r * x : ℝ) : ℂ) =
      ∑ i ∈ Finset.range n, ((n : ℂ)⁻¹ * ((r : ℂ) * (nd ρ n k)⁻¹) ^ i) * ((x : ℂ)) ^ i := fun x => by
    unfold ell
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← mul_pow]; push_cast; ring_nf
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
  rw [Finset.sum_congr rfl fun i hi => by rw [integral_const_mul, hm i hi]]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem ell_cont (ρ : ℝ) (n : ℕ) (k : Fin n) : Continuous (ell ρ n k) := by unfold ell; fun_prop

/-- **Quadrature inequality on a box**. -/
theorem grid_box {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : n ≠ 0) {Λ : ℝ} {F : (Fin 4 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 (5 * ρ))) (hb : ∀ z ∈ ball (0 : Fin 4 → ℂ) (5 * ρ), ‖F z‖ ≤ Λ)
    {h : (Fin 4 → ℝ) → ℝ} (hh : ∀ u ∈ closedBall (0 : Fin 4 → ℝ) (ρ / 4), ((h u : ℝ) : ℂ) = F (cpx u))
    (hh0 : ∀ u, 0 ≤ h u) :
    ∫⁻ u in closedBall (0 : Fin 4 → ℝ) (ρ / 4), ENNReal.ofReal (h u) ≤ ENNReal.ofReal ((ρ / 4) ^ 4 *
      ((π / n) ^ 4 * ∑ g : Fin 4 → Fin n, h (fun i => ρ / 4 * chebNode n (g i)) +
        60 * Λ * (1 / 4) ^ n * ((T4 univ).toReal + π ^ 4))) := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hb 0 (mem_ball_self (by positivity)))
  set r := ρ / 4
  have hr : 0 < r := by positivity
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set E := 60 * Λ * (1 / 4 : ℝ) ^ n
  have hE : 0 ≤ E := by positivity
  have hin : ∀ v ∈ closedBall (0 : Fin 4 → ℝ) 1, r • v ∈ closedBall (0 : Fin 4 → ℝ) r := fun v hv => by
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]; exact mul_le_of_le_one_right hr.le hv
  set P : (Fin 4 → ℝ) → ℂ := fun v => ∑ κ : Fin 4 → Fin n,
    (∏ i, ell ρ n (κ i) ((r * v i : ℝ) : ℂ)) * F (fun i => nd ρ n (κ i))
  have herr : ∀ v ∈ closedBall (0 : Fin 4 → ℝ) 1, |h (r • v) - (P v).re| ≤ E := by
    intro v hv
    have h1 := interpN hρ n 4 Λ hΛ F hF hb (cpx (r • v)) (by
      rw [cpx_norm]; exact mem_closedBall_zero_iff.mp (hin v hv))
    have h2 : h (r • v) - (P v).re = (F (cpx (r • v)) - P v).re := by
      rw [Complex.sub_re, ← hh _ (hin v hv), Complex.ofReal_re]
    rw [h2]
    refine (Complex.abs_re_le_norm _).trans (h1.trans (le_of_eq ?_))
    simp only [E]; norm_num
  have hPc : Continuous P := continuous_finsetSum _ fun κ _ =>
    (continuous_finsetProd _ fun i _ => (ell_cont ρ n (κ i)).comp (by fun_prop)).mul continuous_const
  have hbd : ∀ f : (Fin 4 → ℝ) → ℂ, Continuous f → Integrable f T4 := fun f hf => by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin 4 → ℝ) 1).exists_bound_of_continuousOn hf.continuousOn
    exact (integrable_const B).mono' hf.aestronglyMeasurable (T4_ae.mono fun u hu => hB u hu)
  -- the quadrature is exact for `P`
  have hPe : ∫ v, P v ∂T4 = ((π / n) ^ 4 : ℝ) * ∑ g : Fin 4 → Fin n, P (fun i => chebNode n (g i)) := by
    simp only [P]
    have j1 : ∀ κ : Fin 4 → Fin n, Integrable (fun v : Fin 4 → ℝ =>
        (∏ i, ell ρ n (κ i) ((r * v i : ℝ) : ℂ)) * F (fun i => nd ρ n (κ i))) T4 := fun κ =>
      hbd _ ((continuous_finsetProd _ fun i _ => (ell_cont ρ n (κ i)).comp (by fun_prop)).mul continuous_const)
    rw [integral_finsetSum _ fun κ _ => j1 κ]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [integral_mul_const]
    unfold T4
    rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => ell ρ n (κ i) ((r * x : ℝ) : ℂ))]
    simp_rw [ell_gauss hn]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_univ_sum,
      Fintype.piFinset_univ, ← Finset.sum_mul]
    push_cast; ring
  -- a smooth representative
  set h1 : (Fin 4 → ℝ) → ℝ := fun v => (F (cpx (r • v))).re
  have hh1 : ∀ v ∈ closedBall (0 : Fin 4 → ℝ) 1, h1 v = h (r • v) := fun v hv => by
    simp only [h1]; rw [← hh _ (hin v hv), Complex.ofReal_re]
  have hcpx : Continuous (cpx : (Fin 4 → ℝ) → (Fin 4 → ℂ)) := cpx_cont
  have h1c : ContinuousOn h1 (closedBall 0 1) := by
    refine Complex.continuous_re.comp_continuousOn (hF.continuousOn.comp (hcpx.comp (continuous_const_smul r)).continuousOn
      fun v hv => ?_)
    show cpx (r • v) ∈ _
    rw [mem_ball_zero_iff, cpx_norm]
    have := mem_closedBall_zero_iff.mp (hin v hv)
    simp only [r] at this ⊢; linarith
  have hT : T4.restrict (closedBall 0 1) = T4 := Measure.restrict_eq_self_of_ae_mem T4_ae
  have h1m : AEStronglyMeasurable h1 T4 := by
    rw [← hT]; exact h1c.aestronglyMeasurable measurableSet_closedBall
  have h1i : Integrable h1 T4 := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin 4 → ℝ) 1).exists_bound_of_continuousOn h1c
    exact (integrable_const B).mono' h1m (T4_ae.mono fun u hu => hB u hu)
  have hle : ∫ v, h1 v ∂T4 ≤ (π / n) ^ 4 * ∑ g : Fin 4 → Fin n, h (fun i => r * chebNode n (g i)) +
      E * ((T4 univ).toReal + π ^ 4) := by
    have hPr : Integrable (fun v => (P v).re) T4 := (hbd P hPc).re
    have a1 : ∫ v, h1 v ∂T4 ≤ ∫ v, ((P v).re + E) ∂T4 := integral_mono_ae h1i (hPr.add (integrable_const E))
      (T4_ae.mono fun v hv => by
        have := (abs_le.mp (herr v hv)).2
        show h1 v ≤ (P v).re + E
        rw [hh1 v hv]; linarith)
    rw [integral_add hPr (integrable_const E), integral_const, smul_eq_mul] at a1
    have a2 : ∫ v, (P v).re ∂T4 = (∫ v, P v ∂T4).re := Complex.reCLM.integral_comp_comm (hbd P hPc)
    rw [a2, hPe, Complex.re_ofReal_mul, Complex.re_sum] at a1
    have hnode : ∀ g : Fin 4 → Fin n, (fun i => chebNode n (g i)) ∈ closedBall (0 : Fin 4 → ℝ) 1 := fun g => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; exact fun i => cheb_mem n _
    have a3 : ∑ g : Fin 4 → Fin n, (P fun i => chebNode n (g i)).re ≤
        ∑ g : Fin 4 → Fin n, h (fun i => r * chebNode n (g i)) + (n : ℝ) ^ 4 * E := by
      have : ∑ _g : Fin 4 → Fin n, E = (n : ℝ) ^ 4 * E := by simp
      rw [← this, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g _ => ?_
      have := (abs_le.mp (herr _ (hnode g))).1
      have e : r • (fun i => chebNode n (g i)) = fun i => r * chebNode n (g i) := rfl
      rw [e] at this; linarith
    have hpin : 0 ≤ (π / n) ^ 4 := by positivity
    have a4 := mul_le_mul_of_nonneg_left a3 hpin
    have a5 : (π / n) ^ 4 * ((n : ℝ) ^ 4 * E) = π ^ 4 * E := by rw [div_pow]; field_simp
    have a6 : T4.real univ = (T4 univ).toReal := rfl
    rw [a6] at a1
    rw [mul_add, a5] at a4
    linarith
  -- back to the box
  have hsm : r • closedBall (0 : Fin 4 → ℝ) 1 = closedBall 0 r := by
    rw [smul_closedBall r _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hhc : ContinuousOn h (closedBall 0 r) := by
    have : ContinuousOn (fun u => (F (cpx u)).re) (closedBall (0 : Fin 4 → ℝ) r) := by
      refine Complex.continuous_re.comp_continuousOn (hF.continuousOn.comp hcpx.continuousOn fun u hu => ?_)
      rw [mem_ball_zero_iff, cpx_norm]
      have := mem_closedBall_zero_iff.mp hu
      simp only [r] at this ⊢; linarith
    exact this.congr fun u hu => by
      show h u = (F (cpx u)).re
      rw [← hh u hu, Complex.ofReal_re]
  have hhi : IntegrableOn h (closedBall 0 r) := hhc.integrableOn_compact (isCompact_closedBall _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall hh0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have b1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Fin 4 → ℝ)) h (closedBall 0 1) hr
  rw [hsm, Module.finrank_fin_fun, smul_eq_mul] at b1
  have b2 : ∫ u in closedBall 0 r, h u = r ^ 4 * ∫ v in closedBall (0 : Fin 4 → ℝ) 1, h (r • v) := by
    rw [b1]; field_simp
  rw [b2]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hle) (by positivity)
  have b3 : ∫ v in closedBall (0 : Fin 4 → ℝ) 1, h (r • v) = ∫ v in closedBall (0 : Fin 4 → ℝ) 1, h1 v :=
    setIntegral_congr_fun measurableSet_closedBall fun v hv => (hh1 v hv).symm
  rw [b3]
  exact integral_mono_measure leb4_le (T4_ae.mono fun v hv => by rw [Pi.zero_apply, hh1 v hv]; exact hh0 _) h1i

theorem cheb_inj {n : ℕ} : Function.Injective (chebNode n) := by
  intro i j h
  have hn : 0 < n := i.pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ k : Fin n, (2 * ((k : ℕ) : ℝ) + 1) / (2 * n) * π ∈ Icc 0 π := fun k => by
    have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
    have h1 : (2 * ((k : ℕ) : ℝ) + 1) / (2 * n) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact ⟨by positivity, mul_le_of_le_one_left Real.pi_pos.le h1⟩
  have h1 := Real.injOn_cos (hmem i) (hmem j) h
  have h2 := mul_right_cancel₀ Real.pi_pos.ne' h1
  rw [div_left_inj' (by positivity)] at h2
  exact Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (j : ℕ)))

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- **Product design**: `V` open, of positive measure. -/
theorem prod_design (hσ : SurfDens σ) {V : Set (S.Γ × S.Γ)} (hV : IsOpen V) (hVX : V ⊆ OffDiag S.Γ)
    (hVpos : 0 < (σ.prod σ) V) :
    ∃ KU : Set (S.Γ × S.Γ), IsCompact KU ∧ KU ⊆ V ∧ 0 < (σ.prod σ) KU ∧ ∃ C0 B : ℝ, 0 ≤ C0 ∧ 0 ≤ B ∧
      (∀ q : S.KK, ∀ x ∈ KU, ‖S.GΓ q x‖ ≤ B) ∧
      ∀ n : ℕ, 1 ≤ n → ∃ s r : Fin n × Fin n → S.Γ, Function.Injective s ∧ Function.Injective r ∧
        (∀ a b, (s a, r b) ∈ KU) ∧ ∀ q1 q2 : S.KK, ∫⁻ x in KU, ENNReal.ofReal (S.Hfun q1 q2 x ^ 2) ∂(σ.prod σ) ≤
          ENNReal.ofReal (C0 * (((n : ℝ) ^ 4)⁻¹ * ∑ a, ∑ b, S.Hfun q1 q2 (s a, r b) ^ 2 + (1 / 4) ^ n)) := by
  classical
  haveI hσf : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  haveI : CompactSpace S.Γ := isCompact_iff_compactSpace.mp S.hΓ.compact
  set mm := σ.prod σ
  obtain ⟨⟨x1, x2⟩, hxU, hxs⟩ := Measure.nonempty_inter_support_of_pos hVpos
  have hx := hVX hxU
  obtain ⟨c1⟩ := S.hΓ.chart x1 x1.2
  obtain ⟨c2⟩ := S.hΓ.chart x2 x2.2
  obtain ⟨r, hr, r1, r2, Λ, hΛ, f, hd, hb, hv, hG⟩ :=
    S.H_pull c1 c2 x1.2 x2.2 fun h => hx (Subtype.ext h)
  obtain ⟨s1, hs1, -, C1, hC1, d1⟩ := hσ x1 x1.2 c1
  obtain ⟨s2, hs2, -, C2, hC2, d2⟩ := hσ x2 x2.2 c2
  set ψ := psi c1 c2 x1.2 x2.2
  have hψc : ContinuousOn ψ (ball 0 r) := psi_cont c1 c2 _ _ hr r1 r2
  -- a small box inside `V`
  obtain ⟨s3, hs3, hs3V⟩ : ∃ s3 > 0, ∀ u ∈ ball (0 : Fin 4 → ℝ) s3, ψ u ∈ V := by
    have h1 : ContinuousAt ψ 0 := hψc.continuousAt (ball_mem_nhds _ hr)
    have h2 : V ∈ 𝓝 (ψ 0) := by
      have : ψ 0 = (x1, x2) := psi_zero c1 c2 _ _
      rw [this]; exact hV.mem_nhds hxU
    exact Metric.mem_nhds_iff.mp (h1 h2)
  set ρ := min (min r s3) (min s1 s2) / 5
  have hρ : 0 < ρ := by have := lt_min (lt_min hr hs3) (lt_min hs1 hs2); positivity
  have l1 : 5 * ρ ≤ r := by
    simp only [ρ]; linarith [(min_le_left (min r s3) (min s1 s2)).trans (min_le_left _ _)]
  have l4 : 5 * ρ ≤ s3 := by
    simp only [ρ]; linarith [(min_le_left (min r s3) (min s1 s2)).trans (min_le_right _ _)]
  have l2 : 5 * ρ ≤ s1 := by
    simp only [ρ]; linarith [(min_le_right (min r s3) (min s1 s2)).trans (min_le_left _ _)]
  have l3 : 5 * ρ ≤ s2 := by
    simp only [ρ]; linarith [(min_le_right (min r s3) (min s1 s2)).trans (min_le_right _ _)]
  have hρ4 : 0 < ρ / 4 := by positivity
  set K' := closedBall (0 : Fin 4 → ℝ) (ρ / 4)
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hcb : K' ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  set KU := ψ '' K'
  have hKUc : IsCompact KU := hK'.image_of_continuousOn (hψc.mono hcb)
  have hNo : IsOpen (ψ '' ball 0 (ρ / 4)) := psi_open c1 c2 _ _ hρ4 (by linarith) (by linarith)
  have hKUp : 0 < mm KU := by
    have h1 := (Measure.mem_support_iff_forall _).mp hxs _
      (hNo.mem_nhds ⟨0, mem_ball_self hρ4, psi_zero c1 c2 _ _⟩)
    exact h1.trans_le (measure_mono (image_mono ball_subset_closedBall))
  -- density (radius ρ)
  have k1 : ρ ≤ c1.r := by linarith
  have k2 : ρ ≤ c2.r := by linarith
  have b1 : ball (0 : Fin 2 → ℝ) ρ ⊆ ball 0 s1 := ball_subset_ball (by linarith)
  have b2 : ball (0 : Fin 2 → ℝ) ρ ⊆ ball 0 s2 := ball_subset_ball (by linarith)
  have hinj : InjOn ψ (ball 0 r) := by
    intro u hu v hv huv
    have hu' := (sp_ball hr u).mp hu
    have hv' := (sp_ball hr v).mp hv
    have g1 := c1.phiS_inj x1.2 (ball_subset_ball r1 hu'.1) (ball_subset_ball r1 hv'.1) (congrArg Prod.fst huv)
    have g2 := c2.phiS_inj x2.2 (ball_subset_ball r2 hu'.2) (ball_subset_ball r2 hv'.2) (congrArg Prod.snd huv)
    funext i
    fin_cases i
    · exact congrFun g1 0
    · exact congrFun g1 1
    · exact congrFun g2 0
    · exact congrFun g2 1
  have hKs : KU ⊆ (c1.phiS x1.2 '' ball 0 ρ) ×ˢ (c2.phiS x2.2 '' ball 0 ρ) := by
    rw [← psi_image c1 c2 x1.2 x2.2 hρ]; exact image_mono (closedBall_subset_ball (by linarith))
  have hdens : ∀ P ⊆ KU, MeasurableSet P → mm P ≤ C1 * C2 * volume (K' ∩ ψ ⁻¹' P) := by
    intro P hP hPm
    have h1 := prod_dens (σ := σ) hρ ((c1.phiS_cont x1.2).mono (ball_subset_ball k1))
      ((c2.phiS_cont x2.2).mono (ball_subset_ball k2)) hC2 (fun B hB => d1 B (hB.trans b1))
      (fun B hB => d2 B (hB.trans b2)) hPm (hP.trans hKs)
    refine h1.trans (mul_le_mul_right (measure_mono fun u hu => ?_) _)
    obtain ⟨v, hvK, hvu⟩ := hP hu.2
    have : v = u := hinj (hcb hvK) (ball_subset_ball (by linarith) hu.1) hvu
    exact ⟨this ▸ hvK, hu.2⟩
  have hCf : C1 * C2 ≠ ⊤ := ENNReal.mul_ne_top hC1 hC2
  have hψm : AEMeasurable ψ (volume.restrict K') := (hψc.mono hcb).aemeasurable hK'.measurableSet
  have hmeas : mm.restrict KU ≤ (C1 * C2) • Measure.map ψ (volume.restrict K') := by
    refine Measure.le_iff.mpr fun P hP => ?_
    rw [Measure.restrict_apply hP, Measure.smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hψm hP,
      Measure.restrict_apply' hK'.measurableSet]
    refine (hdens _ inter_subset_right (hP.inter hKUc.measurableSet)).trans (mul_le_mul_right (measure_mono ?_) _)
    exact fun u hu => ⟨hu.2.1, hu.1⟩
  set A := (C1 * C2).toReal
  set D := 60 * Λ ^ 2 * ((T4 univ).toReal + π ^ 4)
  have hD : 0 ≤ D := by positivity
  set C := A * (ρ / 4) ^ 4 * (π ^ 4 + D)
  refine ⟨KU, hKUc, ?_, hKUp, C, Λ, by positivity, hΛ.le, fun q x hx => ?_, fun n hn => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact hs3V u (closedBall_subset_ball (by linarith) hu)
  · obtain ⟨u, hu, rfl⟩ := hx; exact hG q u (hcb hu)
  have hn0 : n ≠ 0 := by omega
  -- nodes
  set nu : Fin n × Fin n → (Fin 2 → ℝ) := fun a => ![ρ / 4 * chebNode n a.1, ρ / 4 * chebNode n a.2]
  have hnu : ∀ a, nu a ∈ ball (0 : Fin 2 → ℝ) ρ := fun a => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hρ]
    have hc : ∀ j, ‖ρ / 4 * chebNode n j‖ < ρ := fun j => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos hρ4]
      have := mul_le_of_le_one_right hρ4.le (cheb_mem n j); linarith
    intro i; fin_cases i
    · exact hc _
    · exact hc _
  have hnui : Function.Injective nu := by
    intro a b hab
    have h1 := congrFun hab 0
    have h2 := congrFun hab 1
    simp only [nu, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    exact Prod.ext (cheb_inj (mul_left_cancel₀ hρ4.ne' h1)) (cheb_inj (mul_left_cancel₀ hρ4.ne' h2))
  set join : (Fin n × Fin n) × (Fin n × Fin n) ≃ (Fin 4 → Fin n) :=
    { toFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      invFun := fun g => ((g 0, g 1), (g 2, g 3))
      left_inv := fun p => rfl
      right_inv := fun g => by funext i; fin_cases i <;> rfl }
  have hψn : ∀ a b, ψ (fun i => ρ / 4 * chebNode n (join (a, b) i)) = (c1.phiS x1.2 (nu a), c2.phiS x2.2 (nu b)) := by
    intro a b
    refine Prod.ext ?_ ?_
    · show c1.phiS x1.2 (sp1 _) = _
      congr 1; funext i; fin_cases i <;> rfl
    · show c2.phiS x2.2 (sp2 _) = _
      congr 1; funext i; fin_cases i <;> rfl
  refine ⟨fun a => c1.phiS x1.2 (nu a), fun b => c2.phiS x2.2 (nu b), fun a b hab => ?_, fun a b hab => ?_,
    fun a b => ?_, fun q1 q2 => ?_⟩
  · exact hnui (c1.phiS_inj x1.2 (ball_subset_ball k1 (hnu a)) (ball_subset_ball k1 (hnu b)) hab)
  · exact hnui (c2.phiS_inj x2.2 (ball_subset_ball k2 (hnu a)) (ball_subset_ball k2 (hnu b)) hab)
  · rw [← hψn]
    refine mem_image_of_mem ψ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hρ4.le]
    intro i
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hρ4]; exact mul_le_of_le_one_right hρ4.le (cheb_mem n _)
  have hHm : Measurable fun x => S.Hfun q1 q2 x ^ 2 :=
    (((S.GΓ_meas q1).norm.pow_const 2).sub ((S.GΓ_meas q2).norm.pow_const 2)).pow_const 2
  have h5r : ball (0 : Fin 4 → ℂ) (5 * ρ) ⊆ ball 0 r := ball_subset_ball l1
  have h1 := grid_box hρ hn0 (Λ := Λ ^ 2) (F := fun z => f q1 q2 z * sharp4 (f q1 q2) z)
    (h := fun u => S.Hfun q1 q2 (ψ u) ^ 2)
    (((hd q1 q2).mul (sharp4_diff hr (hd q1 q2))).mono h5r)
    (fun z hz => by
      have a1 := hb q1 q2 z (h5r hz)
      have a2 : ‖sharp4 (f q1 q2) z‖ ≤ Λ := by
        unfold sharp4; rw [RCLike.norm_conj]; exact hb q1 q2 _ (cj_ball hr (h5r hz))
      rw [norm_mul, sq]; exact mul_le_mul a1 a2 (norm_nonneg _) hΛ.le)
    (fun u hu => by
      show _ = f q1 q2 (cpx u) * sharp4 (f q1 q2) (cpx u)
      rw [sharp4_real, hv q1 q2 u (hcb hu), sq_abs])
    (fun u => sq_nonneg _)
  have h2 : ∫⁻ x in KU, ENNReal.ofReal (S.Hfun q1 q2 x ^ 2) ∂mm ≤
      C1 * C2 * ∫⁻ u in K', ENNReal.ofReal (S.Hfun q1 q2 (ψ u) ^ 2) := by
    refine (lintegral_mono' hmeas le_rfl).trans (le_of_eq ?_)
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_map' hHm.ennreal_ofReal.aemeasurable hψm]
  have hsum : ∑ g : Fin 4 → Fin n, S.Hfun q1 q2 (ψ fun i => ρ / 4 * chebNode n (g i)) ^ 2 =
      ∑ a, ∑ b, S.Hfun q1 q2 (c1.phiS x1.2 (nu a), c2.phiS x2.2 (nu b)) ^ 2 := by
    rw [← join.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hψn]
  refine h2.trans ((mul_le_mul_right h1 _).trans ?_)
  rw [← ENNReal.ofReal_toReal hCf, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [hsum]
  set Y := ∑ a, ∑ b, S.Hfun q1 q2 (c1.phiS x1.2 (nu a), c2.phiS x2.2 (nu b)) ^ 2
  have hY : 0 ≤ Y := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set W := ((n : ℝ) ^ 4)⁻¹ * Y
  have hW : 0 ≤ W := by positivity
  have hη : (0 : ℝ) < (1 / 4) ^ n := by positivity
  have hA4 : 0 ≤ A * (ρ / 4) ^ 4 := by positivity
  calc A * ((ρ / 4) ^ 4 * ((π / n) ^ 4 * Y + 60 * Λ ^ 2 * (1 / 4) ^ n * ((T4 univ).toReal + π ^ 4))) =
        A * (ρ / 4) ^ 4 * (π ^ 4 * W + D * (1 / 4) ^ n) := by
          simp only [W, D]; rw [div_pow]; ring
    _ ≤ A * (ρ / 4) ^ 4 * ((π ^ 4 + D) * (W + (1 / 4) ^ n)) := by
        refine mul_le_mul_of_nonneg_left ?_ hA4
        have p1 : 0 ≤ π ^ 4 * (1 / 4 : ℝ) ^ n := by positivity
        have p2 := mul_nonneg hD hW
        nlinarith
    _ = C * (W + (1 / 4) ^ n) := by simp only [C]; ring

/-- **Upper bound for product designs**: `n²` sources and `n²` receivers, `m = n⁴` pairs in all. -/
theorem smp_prod (X : S.ExtR) (hσ : SurfDens σ) {V : Set (S.Γ × S.Γ)} (hV : IsOpen V)
    (hVX : V ⊆ OffDiag S.Γ) (hVpos : 0 < (σ.prod σ) V) (hne : S.KP.Nonempty) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ s r : Fin n × Fin n → S.Γ, Function.Injective s ∧ Function.Injective r ∧
      (∀ a b, (s a, r b) ∈ V) ∧ ∀ m : ℕ, m = n ^ 4 →
      ∀ (e : Fin m ≃ (Fin n × Fin n) × (Fin n × Fin n)) (ε : ℝ), 0 ≤ ε → ε ≤ Real.exp (-1) →
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ fun i => (s (e i).1, r (e i).2)) 0)
            (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 4)) (Real.log (1 / ε) ^ (-(S.s - t)))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ fun i => (s (e i).1, r (e i).2)) 0)
            (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 4)) (Real.log (1 / ε) ^ (-(S.s - t)))) := by
  obtain ⟨KU, hKUc, hKU, hKUp, C0, B, hC0, hB, hGB, hdes⟩ := prod_design hσ hV hVX hVpos
  obtain ⟨C, hC, hrate⟩ := pair_core X hσ hKUc.measurableSet (hKU.trans hVX) hKUp hC0 hB hGB ht hts
  set p := S.s - t
  have hp : 0 < p := by simp only [p]; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C1 := C * Real.log 2 ^ (-p) + C
  have hC1 : 0 < C1 := by positivity
  refine ⟨C1, hC1, fun n hn => ?_⟩
  obtain ⟨s, r, s1, s2, s3, s4⟩ := hdes n hn
  refine ⟨s, r, s1, s2, fun a b => hKU (s3 a b), fun m hmn4 e ε hε hε1 => ?_⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : 0 < m := by rw [hmn4]; exact Nat.pow_pos hn
  have hmr4 : (m : ℝ) = (n : ℝ) ^ 4 := by rw [hmn4]; push_cast; rfl
  have hmn : (m : ℝ) ^ (-p / 4) = (n : ℝ) ^ (-p) := by
    rw [hmr4, ← Real.rpow_natCast, ← Real.rpow_mul hnr.le]; congr 1; push_cast; ring
  set z : Fin m → S.Γ × S.Γ := fun i => (s (e i).1, r (e i).2)
  have hz := hrate n m hm0 z (fun i => s3 _ _) fun q1 q2 => by
    have e1 : ∑ i, S.Hfun q1 q2 (z i) ^ 2 = ∑ a, ∑ b, S.Hfun q1 q2 (s a, r b) ^ 2 := by
      rw [← Fintype.sum_prod_type', ← e.sum_comp]
    rw [e1, hmr4]; exact s4 q1 q2
  have hmain : ∀ q1 q2 : S.KK, ‖dMZ z q1 - dMZ z q2‖ ≤ 2 * (Real.sqrt m * ε) →
      hsN t (fun x => q1.1 x - q2.1 x) ≤ C1 * max ((m : ℝ) ^ (-p / 4)) (Real.log (1 / ε) ^ (-p)) := by
    intro q1 q2 hd
    rw [hmn]
    have hNl : 0 < n * Real.log 2 := by positivity
    have h2N : (1 / 2 : ℝ) ^ n = Real.exp (-(n * Real.log 2)) := by
      rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    have hNpow : (n * Real.log 2) ^ (-p) = Real.log 2 ^ (-p) * (n : ℝ) ^ (-p) := by
      rw [Real.mul_rpow hnr.le hl2.le]; ring
    have hnp : 0 < (n : ℝ) ^ (-p) := Real.rpow_pos_of_pos hnr _
    have hfin : ∀ v : ℝ, 0 ≤ v → C * ((n * Real.log 2) ^ (-p) + v) ≤ C1 * max ((n : ℝ) ^ (-p)) v := by
      intro v hv
      have k1 := le_max_left ((n : ℝ) ^ (-p)) v
      have k2 := le_max_right ((n : ℝ) ^ (-p)) v
      set W := max ((n : ℝ) ^ (-p)) v
      have hcp : 0 ≤ Real.log 2 ^ (-p) := by positivity
      rw [hNpow]
      calc _ ≤ C * (Real.log 2 ^ (-p) * W + W) := mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left k1 hcp) k2) hC.le
        _ = C1 * W := by simp only [C1]; ring
    rcases hε.eq_or_lt with h0 | h0
    · subst h0
      have h1 := hz 0 (n * Real.log 2) le_rfl hNl (Real.exp_pos _).le h2N.le q1 q2 hd
      have e0 : Real.log (1 / 0) ^ (-p) = 0 := by
        rw [div_zero, Real.log_zero, Real.zero_rpow (by linarith)]
      rw [e0]
      have := hfin 0 le_rfl
      rw [add_zero] at this; exact h1.trans this
    · set L := Real.log (1 / ε)
      have hL : 1 ≤ L := by
        simp only [L]; rw [one_div, Real.log_inv, le_neg]
        calc Real.log ε ≤ Real.log (Real.exp (-1)) := Real.log_le_log h0 hε1
          _ = -1 := Real.log_exp _
      have hεL : ε = Real.exp (-L) := by simp only [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log h0]
      have hx : 0 < min L (n * Real.log 2) := lt_min (by linarith) hNl
      have h1 := hz ε (min L (n * Real.log 2)) hε hx
        (hεL.le.trans (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))))
        (by rw [h2N]; exact Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))) q1 q2 hd
      rw [min_rpow_neg (by linarith) hNl hp.le] at h1
      refine h1.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hC.le) (hfin (L ^ (-p)) (by positivity)))
      have a1 : 0 ≤ L ^ (-p) := by positivity
      have a2 : 0 ≤ (n * Real.log 2) ^ (-p) := by positivity
      exact max_le (by linarith) (by linarith)
  exact ⟨risk_le hts.le ht hne (dMZ_cont z) hmain, risk_le hts.le ht hne (dCZ_cont z) fun q1 q2 hd =>
    hmain q1 q2 ((dM_le_dC z q1 q2).trans hd)⟩

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.grid_box
#print axioms PaperVerify.IM8.Setup.smp_prod
