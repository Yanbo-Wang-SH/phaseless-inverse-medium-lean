import PaperVerify.IM8Scattered

/-!
# (eq:flux) in lem:sign and the Rellich step (with a point source)

`w` is the scattered field of a point source at `y` (`IsScattered`), `w = Φ∗g`. The far field (up to the constant
`1/4π`) is `F(η) = e^{ikη·y} + ∫e^{ikη·z}g(z)dz`.
* **`flux_id`**: `k ∫_{S²}|F/4π|² = k/(4π) + Im w(y)`, which is (eq:flux). The proof uses the energy identity and
  averaging over plane waves instead of the paper's Green identity on `B_{R∞} ∖ B_ε(y)`;
* **`rellich_src`**: `F = 0` ⇒ `Φ(·,y) + w = 0` outside a large ball.
-/

open MeasureTheory Metric Set Filter
open PaperVerify.PDE
open scoped Real RealInnerProductSpace ComplexConjugate

namespace PaperVerify.IM8

variable {k R : ℝ} {g U : E3 → ℂ}

/-- `∫e^{−ikη·z}g(z)dz`. -/
noncomputable def farN (k : ℝ) (g : E3 → ℂ) (η : E3) : ℂ := ∫ z, pw k η z * g z

theorem farN_neg (k : ℝ) (g : E3 → ℂ) (η : E3) : farN k g η = farG k g (-η) := by
  unfold farN farG; simp_rw [pwb_neg]

/-- Formula for the projection of a volume potential on a sphere onto spherical harmonics. -/
theorem proj_form {r : ℝ} (hr : R < r) (hk : 0 < k) (hgi : Integrable g)
    (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0) (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z)
    {l : ℕ} {p : E3 → ℝ} (hp : IM3.SH l p) :
    ∫ η : S2, U (r • (η : E3)) * (IM3.res p η : ℂ) ∂sigma2 =
      (Complex.I ^ (l + 1) * k * IM3.hl l (k * r)) * ((((4 * π)⁻¹ : ℝ) : ℂ) *
        ∫ η : S2, farN k g η * (IM3.res p η : ℂ) ∂sigma2) := by
  have hpc : Continuous (IM3.res p) := hp.1.1.continuous.comp continuous_subtype_val
  have hY : Continuous fun η : S2 => (IM3.res p η : ℂ) := Complex.continuous_ofReal.comp hpc
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hY.continuousOn
  have hB' : ∀ η, ‖(IM3.res p η : ℂ)‖ ≤ B := fun η => hB η (mem_univ η)
  have hmem : ∀ z, g z ≠ 0 → z ∈ ball (0 : E3) R := fun z hz => by
    by_contra hc; exact hz (hgs z hc)
  have hm1 : AEStronglyMeasurable (fun w : S2 × E3 => PhiK k (r • (w.1 : E3), w.2))
      (sigma2.prod volume) := by
    have hc : Continuous fun w : S2 × E3 => (r • (w.1 : E3), w.2) :=
      ((continuous_subtype_val.comp continuous_fst).const_smul r).prodMk continuous_snd
    exact ((PhiK_measurable k).measurable.comp hc.measurable).aestronglyMeasurable
  have hint := prod_int (A := fun w : S2 × E3 => PhiK k (r • (w.1 : E3), w.2)) hgi hm1 hY
    (inv_nonneg.mpr (by linarith : 0 ≤ r - R))
    (fun w hw => far_kernel_bound hr k w.1 (hmem w.2 hw)) hB'
  have hint2 := prod_int (A := fun w : S2 × E3 => pw k w.1 w.2) hgi
    (pw_cont k (continuous_subtype_val.comp continuous_fst) continuous_snd).aestronglyMeasurable hY
    zero_le_one (fun w _ => (pw_norm k w.1 w.2).le) hB'
  have e1 : ∫ η : S2, U (r • (η : E3)) * (IM3.res p η : ℂ) ∂sigma2 =
      ∫ η : S2, (∫ z, PhiK k (r • (η : E3), z) * g z * (IM3.res p η : ℂ)) ∂sigma2 := by
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show U (r • (η : E3)) * (IM3.res p η : ℂ) = ∫ z, PhiK k (r • (η : E3), z) * g z * (IM3.res p η : ℂ)
    rw [hU]; exact (integral_mul_const _ _).symm
  have e2 : ∀ z, ∫ η : S2, PhiK k (r • (η : E3), z) * g z * (IM3.res p η : ℂ) ∂sigma2 =
      (Complex.I ^ (l + 1) * k * IM3.hl l (k * r)) * ((((4 * π)⁻¹ : ℝ) : ℂ) *
        ∫ η : S2, pw k η z * g z * (IM3.res p η : ℂ) ∂sigma2) := by
    intro z
    by_cases hz : g z = 0
    · simp [hz]
    · exact layer_col hk hp ((mem_ball_zero_iff.mp (hmem z hz)).trans hr) (g z)
  have e3 : ∫ z, ∫ η : S2, pw k η z * g z * (IM3.res p η : ℂ) ∂sigma2 =
      ∫ η : S2, farN k g η * (IM3.res p η : ℂ) ∂sigma2 := by
    rw [← integral_integral_swap hint2]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    exact integral_mul_const _ _
  rw [e1, integral_integral_swap hint]
  simp only [e2]
  rw [integral_const_mul, integral_const_mul, e3]

/-- A continuous function orthogonal to all spherical harmonics is zero. -/
theorem sphere_zero {u : S2 → ℂ} (huc : Continuous u)
    (h0 : ∀ l p, IM3.SH l p → ∫ η : S2, u η * (IM3.res p η : ℂ) ∂sigma2 = 0) (η : S2) : u η = 0 := by
  have hui : Integrable u sigma2 := integrable_S2c huc
  -- for SHspan
  have h1 : ∀ f ∈ IM3.SHspan, Continuous f → ∫ η, u η * (f η : ℂ) ∂sigma2 = 0 := by
    intro f hf _
    obtain ⟨N, p, hp, hfe⟩ := IM3.span_repr hf
    have hpi : ∀ l, Integrable (fun η => u η * (IM3.res (p l) η : ℂ)) sigma2 := fun l =>
      integrable_S2c (huc.mul (Complex.continuous_ofReal.comp
        ((hp l).1.1.continuous.comp continuous_subtype_val)))
    have e : ∀ η, u η * (f η : ℂ) = ∑ l ∈ Finset.range N, u η * (IM3.res (p l) η : ℂ) := by
      intro η; rw [hfe N le_rfl η]; simp [Finset.mul_sum]
    simp_rw [e]
    rw [integral_finsetSum _ fun l _ => hpi l]
    exact Finset.sum_eq_zero fun l _ => h0 l (p l) (hp l)
  -- for continuous functions
  have h2 : ∀ f : S2 → ℝ, Continuous f → ∫ η, u η * (f η : ℂ) ∂sigma2 = 0 := by
    intro f hf
    set A := ∫ η, ‖u η‖ ∂sigma2
    have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
    have hle : ∀ ε > 0, ‖∫ η, u η * (f η : ℂ) ∂sigma2‖ ≤ ε * A := by
      intro ε hε
      obtain ⟨h, hh, hhc, hhf⟩ := IM3.SH_dense hf hε
      have i1 : Integrable (fun η => u η * (f η : ℂ)) sigma2 :=
        integrable_S2c (huc.mul (Complex.continuous_ofReal.comp hf))
      have i2 : Integrable (fun η => u η * (h η : ℂ)) sigma2 :=
        integrable_S2c (huc.mul (Complex.continuous_ofReal.comp hhc))
      have e : ∫ η, u η * (f η : ℂ) ∂sigma2 = ∫ η, (u η * (f η : ℂ) - u η * (h η : ℂ)) ∂sigma2 := by
        rw [integral_sub i1 i2, h1 h hh hhc, sub_zero]
      rw [e, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hui.norm.const_mul ε) (Eventually.of_forall fun η => ?_)
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hhf η).le (norm_nonneg _)
    have h0 : ‖∫ η, u η * (f η : ℂ) ∂sigma2‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hle (ε / (A + 1)) (by positivity)
      have h3 : ε / (A + 1) * A ≤ ε := by rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      linarith
    exact norm_le_zero_iff.mp h0
  -- `∫|u|² = 0`
  have h3 : ∫ η, ‖u η‖ ^ 2 ∂sigma2 = 0 := by
    have r1 := h2 (fun η => (u η).re) (Complex.continuous_re.comp huc)
    have r2 := h2 (fun η => (u η).im) (Complex.continuous_im.comp huc)
    have i1 : Integrable (fun η => u η * ((u η).re : ℂ)) sigma2 :=
      integrable_S2c (huc.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp huc)))
    have i2 : Integrable (fun η => Complex.I * (u η * ((u η).im : ℂ))) sigma2 :=
      (integrable_S2c (huc.mul (Complex.continuous_ofReal.comp
        (Complex.continuous_im.comp huc)))).const_mul _
    have e : ∀ η, ((‖u η‖ ^ 2 : ℝ) : ℂ) = u η * ((u η).re : ℂ) - Complex.I * (u η * ((u η).im : ℂ)) := by
      intro η
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have : conj (u η) = ((u η).re : ℂ) - Complex.I * ((u η).im : ℂ) := by
        apply Complex.ext <;> simp
      rw [this]; ring
    have hC : ((∫ η, ‖u η‖ ^ 2 ∂sigma2 : ℝ) : ℂ) = 0 := by
      rw [← integral_complex_ofReal]
      calc ∫ η, ((‖u η‖ ^ 2 : ℝ) : ℂ) ∂sigma2
          = ∫ η, (u η * ((u η).re : ℂ) - Complex.I * (u η * ((u η).im : ℂ))) ∂sigma2 := by
            congr 1; funext η; exact e η
        _ = 0 := by rw [integral_sub i1 i2, r1, integral_const_mul, r2]; simp
    exact_mod_cast hC
  haveI : Measure.IsOpenPosMeasure sigma2 := by unfold sigma2; infer_instance
  have hcont : Continuous fun η : S2 => ‖u η‖ ^ 2 := huc.norm.pow 2
  have h5 := (integral_eq_zero_iff_of_nonneg (fun η => sq_nonneg _) (integrable_S2c hcont)).mp h3
  have h6 := (Continuous.ae_eq_iff_eq sigma2 hcont continuous_const).mp h5
  have h7 : ‖u η‖ ^ 2 = 0 := congrFun h6 η
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h7)

theorem kern_cont {X : Type*} [TopologicalSpace X] (k : ℝ) {d : X → ℝ} (hd : Continuous d)
    (hpos : ∀ x, 0 < d x) :
    Continuous fun x => Complex.exp (Complex.I * k * (d x : ℂ)) / ((4 * Real.pi * d x : ℝ) : ℂ) := by
  have h1 : Continuous fun x => (d x : ℂ) := Complex.continuous_ofReal.comp hd
  have h2 : Continuous fun x => ((4 * Real.pi * d x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul hd)
  have h3 : Continuous fun x => Complex.exp (Complex.I * k * (d x : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul h1)
  have h4 : ∀ x, ((4 * Real.pi * d x : ℝ) : ℂ) ≠ 0 := fun x => by
    have h5 := hpos x
    exact Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos four_pos Real.pi_pos) h5).ne'
  simp_rw [div_eq_mul_inv]
  exact h3.mul (h2.inv₀ h4)

theorem Phi_sphere_cont {r : ℝ} {y : E3} (hy : ‖y‖ < r) (k : ℝ) :
    Continuous fun η : S2 => PhiK k (r • (η : E3), y) := by
  have hr0 : 0 < r := (norm_nonneg y).trans_lt hy
  have hc : Continuous fun η : S2 => ‖r • (η : E3) - y‖ :=
    ((continuous_subtype_val.const_smul r).sub continuous_const).norm
  have hp : ∀ η : S2, 0 < ‖r • (η : E3) - y‖ := fun η => by
    have h2 := norm_sub_norm_le (r • (η : E3)) y
    rw [norm_smul, mem_sphere_zero_iff_norm.mp η.2, mul_one, Real.norm_eq_abs, abs_of_pos hr0] at h2
    linarith
  refine (kern_cont k hc hp).congr fun η => ?_
  rw [PhiK_eq_Phi]; simp only [Phi]
  rw [show Complex.I * (k : ℂ) * ((‖r • (η : E3) - y‖ : ℝ) : ℂ) =
    ((k * ‖r • (η : E3) - y‖ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
  push_cast; ring

/-- **Rellich's lemma with a point source**. -/
theorem rellich_src (hk : 0 < k) (hg : MemLp g 2) (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) {y : E3} (hyR : ‖y‖ ≤ R)
    (hfar : ∀ η : S2, pwb k η y + farG k g η = 0) {x : E3} (hx : R < ‖x‖) :
    PhiK k (x, y) + U x = 0 := by
  have hgi := g_int hg hgs
  set r := ‖x‖
  have hr0 : 0 < r := ((norm_nonneg y).trans hyR).trans_lt hx
  have hyr : ‖y‖ < r := hyR.trans_lt hx
  have c1 := Phi_sphere_cont hyr k
  have c2 : Continuous fun η : S2 => U (r • (η : E3)) := U_sphere_cont hx hgi hgs hU
  have hz : ∀ η : S2, PhiK k (r • (η : E3), y) + U (r • (η : E3)) = 0 := by
    refine sphere_zero (c1.add c2) fun l p hp => ?_
    have hpc : Continuous fun η : S2 => (IM3.res p η : ℂ) :=
      Complex.continuous_ofReal.comp (hp.1.1.continuous.comp continuous_subtype_val)
    have i1 : Integrable (fun η : S2 => PhiK k (r • (η : E3), y) * (IM3.res p η : ℂ)) sigma2 :=
      integrable_S2c (c1.mul hpc)
    have i2 : Integrable (fun η : S2 => U (r • (η : E3)) * (IM3.res p η : ℂ)) sigma2 :=
      integrable_S2c (c2.mul hpc)
    simp_rw [add_mul]
    rw [integral_add i1 i2, proj_form hx hk hgi hgs hU hp]
    have h1 := layer_col hk hp hyr 1
    simp only [mul_one] at h1
    rw [h1, ← mul_add, ← mul_add]
    have j1 : Integrable (fun η : S2 => pw k η y * (IM3.res p η : ℂ)) sigma2 :=
      integrable_S2c ((pw_cont k continuous_subtype_val continuous_const).mul hpc)
    have e : ∀ η : S2, farN k g η * (IM3.res p η : ℂ) = -(pw k η y * (IM3.res p η : ℂ)) := by
      intro η
      have h2 := hfar (sphRot (LinearIsometryEquiv.neg ℝ) η)
      have h3 : ((sphRot (LinearIsometryEquiv.neg ℝ) η : S2) : E3) = -(η : E3) := by
        rw [sphRot_val]; rfl
      rw [h3, ← pwb_neg, ← farN_neg] at h2
      rw [← neg_mul]; congr 1
      exact eq_neg_of_add_eq_zero_right h2
    simp_rw [e]
    rw [integral_neg, add_neg_cancel, mul_zero, mul_zero]
  have hmem : r⁻¹ • x ∈ sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
  have h7 := hz ⟨r⁻¹ • x, hmem⟩
  have h8 : r • (r⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  simp only [h8] at h7
  exact h7

/-! ## (eq:flux) -/

/-- `ik/8π²`. -/
noncomputable def kap (k : ℝ) : ℂ := ((k / (8 * π ^ 2) : ℝ) : ℂ) * Complex.I

theorem kap_im (k S : ℝ) : (kap k * (S : ℂ)).im = k / (8 * π ^ 2) * S := by
  have : kap k * (S : ℂ) = ((k / (8 * π ^ 2) * S : ℝ) : ℂ) * Complex.I := by
    unfold kap; rw [Complex.ofReal_mul]; ring
  rw [this, Complex.mul_I_im, Complex.ofReal_re]

theorem flux_A (hg : MemLp g 2) (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z) :
    kap k * ((∫ η : S2, ‖farG k g η‖ ^ 2 ∂sigma2 : ℝ) : ℂ) =
      (∫ x, U x * conj (g x)) - conj (∫ x, U x * conj (g x)) := by
  have hgi := g_int hg hgs
  have hc := conj_memLp hg
  have hcs : ∀ z, z ∉ ball (0 : E3) R → conj (g z) = 0 := fun z hz => by rw [hgs z hz, map_zero]
  have hi := pair_int k hg hc hgs hcs
  have hsw : ∀ p : E3 × E3, conj (PhiK k p) * (g p.2 * conj (g p.1)) =
      conj (PhiK k p.swap * (g p.swap.2 * conj (g p.swap.1))) := fun p => by
    have : PhiK k p.swap = PhiK k p := by simp only [PhiK, Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
    rw [this]; simp only [map_mul, Complex.conj_conj, Prod.fst_swap, Prod.snd_swap]; ring
  have hi2 : Integrable (fun p : E3 × E3 => conj (PhiK k p) * (g p.2 * conj (g p.1)))
      (volume.prod volume) := by
    simp_rw [hsw]
    exact (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).mpr hi.swap
  have e : ∀ p : E3 × E3, (PhiK k p - conj (PhiK k p)) * (g p.2 * conj (g p.1)) =
      PhiK k p * (g p.2 * conj (g p.1)) - conj (PhiK k p) * (g p.2 * conj (g p.1)) := fun p => by ring
  have h1 : ∫ p : E3 × E3, (PhiK k p - conj (PhiK k p)) * (g p.2 * conj (g p.1)) ∂(volume.prod volume) =
      (∫ x, U x * conj (g x)) - conj (∫ x, U x * conj (g x)) := by
    simp_rw [e]
    rw [integral_sub hi hi2]
    simp_rw [hsw]
    rw [integral_conj, integral_prod_swap (f := fun p : E3 × E3 => PhiK k p * (g p.2 * conj (g p.1))),
      pair_eq k hg hc hgs hcs hU]
  have h2 : ∫ p : E3 × E3, (PhiK k p - conj (PhiK k p)) * (g p.2 * conj (g p.1)) ∂(volume.prod volume) =
      kap k * ∫ p : E3 × E3, ∫ η : S2, pw k η (p.1 - p.2) * gg g p ∂sigma2 ∂(volume.prod volume) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_prod] with p hp
    have h3 : PhiK k p - conj (PhiK k p) = _ := im_kernel k hp
    rw [h3, integral_mul_const]
    show _ * gg g p = _
    unfold kap; ring
  rw [← h1, h2, integral_integral_swap (triple_int hgi k)]
  simp_rw [inner_sq hgi k]
  rw [integral_complex_ofReal]

theorem flux_B (hgi : Integrable g) {y : E3} :
    kap k * ∫ η : S2, conj (pwb k η y) * farG k g η ∂sigma2 =
      ∫ z, (PhiK k (y, z) - conj (PhiK k (y, z))) * g z := by
  have hint : Integrable (fun w : S2 × E3 => pw k w.1 (y - w.2) * g w.2) (sigma2.prod volume) := by
    have h1 : Integrable (fun w : S2 × E3 => g w.2) (sigma2.prod volume) := hgi.comp_snd sigma2
    refine h1.norm.mono' ((pw_cont k (continuous_subtype_val.comp continuous_fst)
      (continuous_const.sub continuous_snd)).aestronglyMeasurable.mul h1.aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
    rw [norm_mul, pw_norm, one_mul]
  have e1 : ∫ η : S2, conj (pwb k η y) * farG k g η ∂sigma2 =
      ∫ η : S2, ∫ z, pw k η (y - z) * g z ∂volume ∂sigma2 := by
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show conj (pwb k η y) * farG k g η = ∫ z, pw k η (y - z) * g z
    unfold farG
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show conj (pwb k η y) * (pwb k η z * g z) = pw k η (y - z) * g z
    rw [pw_sub]; ring
  rw [e1, integral_integral_swap hint, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ z : E3, z ≠ y := compl_mem_ae_iff.mpr (measure_singleton y)
  filter_upwards [hne] with z hz
  rw [im_kernel k hz.symm, integral_mul_const]
  unfold kap; ring

/-- **(eq:flux)**. -/
theorem flux_id (hk : 0 < k) {q : E3 → ℂ} (hq : ∀ x, (q x).im = 0) {y : E3} (hg : MemLp g 2)
    (hgs : ∀ z, z ∉ ball (0 : E3) R → g z = 0)
    (hgq : ∀ᵐ x, g x = q x * (PhiK k (x, y) + U x)) (hU : ∀ x, U x = ∫ z, PhiK k (x, z) * g z)
    {d₀ : ℝ} (hd : 0 < d₀) (hy : ∀ x, g x ≠ 0 → d₀ ≤ ‖y - x‖) :
    k / (4 * π) + (U y).im =
      k / (16 * π ^ 2) * ∫ η : S2, ‖pwb k η y + farG k g η‖ ^ 2 ∂sigma2 := by
  have hgi := g_int hg hgs
  have hc := conj_memLp hg
  have hcs : ∀ z, z ∉ ball (0 : E3) R → conj (g z) = 0 := fun z hz => by rw [hgs z hz, map_zero]
  have hmK : Measurable fun x => PhiK k (x, y) :=
    (PhiK_measurable k).measurable.comp measurable_prodMk_right
  have hmK' : Measurable fun x => PhiK k (y, x) :=
    (PhiK_measurable k).measurable.comp measurable_prodMk_left
  have hbd : ∀ x, g x ≠ 0 → ‖PhiK k (x, y)‖ ≤ d₀⁻¹ := fun x hx => by
    refine (norm_PhiK_le k _).trans ?_
    rw [Real.rpow_neg_one, norm_sub_rev]
    exact inv_anti₀ hd (hy x hx)
  -- integrability
  have iF : Integrable fun x => PhiK k (x, y) * conj (g x) := by
    refine (hgi.norm.const_mul d₀⁻¹).mono' (hmK.aestronglyMeasurable.mul (conj_int hgi).1)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : g x = 0
    · rw [hx]; simp
    · rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul_of_nonneg_right (hbd x hx) (norm_nonneg _)
  have iG : Integrable fun x => PhiK k (y, x) * g x := by
    refine (hgi.norm.const_mul d₀⁻¹).mono' (hmK'.aestronglyMeasurable.mul hgi.1)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : g x = 0
    · rw [hx]; simp
    · rw [norm_mul, PhiK_symm]; exact mul_le_mul_of_nonneg_right (hbd x hx) (norm_nonneg _)
  have iE : Integrable fun x => U x * conj (g x) := by
    refine (pair_int k hg hc hgs hcs).integral_prod_left.congr (Eventually.of_forall fun x => ?_)
    show ∫ z, PhiK k (x, z) * (g z * conj (g x)) = U x * conj (g x)
    rw [hU, ← integral_mul_const]
    congr 1; funext z; ring
  set F := ∫ x, PhiK k (x, y) * conj (g x)
  set E := ∫ x, U x * conj (g x)
  have hreal : conj (F + E) = F + E := by
    have : F + E = ∫ x, (PhiK k (x, y) * conj (g x) + U x * conj (g x)) := (integral_add iF iE).symm
    rw [this, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hgq] with x hx
    rw [← add_mul, hx]
    have hqr : conj (q x) = q x := Complex.conj_eq_iff_im.mpr (hq x)
    simp only [map_mul, Complex.conj_conj, hqr]; ring
  have hA := flux_A (k := k) hg hgs hU
  have hB := flux_B (k := k) hgi (y := y)
  set A : ℝ := ∫ η : S2, ‖farG k g η‖ ^ 2 ∂sigma2
  set B := ∫ η : S2, conj (pwb k η y) * farG k g η ∂sigma2
  have hB2 : kap k * B = U y - conj F := by
    rw [hB, hU y]
    have e : ∀ z, (PhiK k (y, z) - conj (PhiK k (y, z))) * g z =
        PhiK k (y, z) * g z - conj (PhiK k (z, y) * conj (g z)) := fun z => by
      rw [map_mul, Complex.conj_conj, PhiK_symm k z y]; ring
    simp_rw [e]
    rw [integral_sub iG (conj_int iF), integral_conj]
  -- expand the square
  have cf := farG_cont (k := k) hgi
  have cp : Continuous fun η : S2 => pwb k η y := pwb_cont k continuous_subtype_val continuous_const
  have hS : ((∫ η : S2, ‖pwb k η y + farG k g η‖ ^ 2 ∂sigma2 : ℝ) : ℂ) =
      ((4 * π : ℝ) : ℂ) + (A : ℂ) + B + conj B := by
    have e : ∀ η : S2, ((‖pwb k η y + farG k g η‖ ^ 2 : ℝ) : ℂ) =
        ((1 + ‖farG k g η‖ ^ 2 : ℝ) : ℂ) + conj (pwb k η y) * farG k g η +
          conj (conj (pwb k η y) * farG k g η) := by
      intro η
      have n1 : conj (pwb k η y) * pwb k η y = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, pwb_norm]; norm_num
      have n2 : ((‖farG k g η‖ ^ 2 : ℝ) : ℂ) = conj (farG k g η) * farG k g η := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have n3 : ((‖pwb k η y + farG k g η‖ ^ 2 : ℝ) : ℂ) =
          conj (pwb k η y + farG k g η) * (pwb k η y + farG k g η) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [n3, Complex.ofReal_add, n2, map_add, map_mul, Complex.conj_conj, Complex.ofReal_one]
      linear_combination n1
    have c2 : Continuous fun η : S2 => conj (pwb k η y) * farG k g η :=
      (Complex.continuous_conj.comp cp).mul cf
    have i1 : Integrable (fun η : S2 => ((1 + ‖farG k g η‖ ^ 2 : ℝ) : ℂ)) sigma2 :=
      integrable_S2c (Complex.continuous_ofReal.comp (continuous_const.add (cf.norm.pow 2)))
    have i2 := integrable_S2c c2
    have i3 : Integrable (fun η : S2 => conj (conj (pwb k η y) * farG k g η)) sigma2 :=
      integrable_S2c (Complex.continuous_conj.comp c2)
    have i4 : ∫ η : S2, (1 + ‖farG k g η‖ ^ 2) ∂sigma2 = 4 * π + A := by
      have j1 : Integrable (fun _ : S2 => (1 : ℝ)) sigma2 := integrable_S2c continuous_const
      have j2 : Integrable (fun η : S2 => ‖farG k g η‖ ^ 2) sigma2 := integrable_S2c (cf.norm.pow 2)
      rw [integral_add j1 j2]
      congr 1
      simp only [integral_const, smul_eq_mul, mul_one]; exact sigma2_univ
    rw [← integral_complex_ofReal]
    simp_rw [e]
    have i12 : Integrable (fun η : S2 => ((1 + ‖farG k g η‖ ^ 2 : ℝ) : ℂ) +
        conj (pwb k η y) * farG k g η) sigma2 := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_conj, integral_complex_ofReal, i4]
    push_cast; ring
  -- combine
  have hkc : conj (kap k) = -kap k := by
    unfold kap; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hB3 : kap k * conj B = F - conj (U y) := by
    have := congrArg conj hB2
    rw [map_mul, hkc, map_sub, Complex.conj_conj] at this
    linear_combination -this
  have hE : E - conj E = conj F - F := by
    rw [map_add] at hreal; linear_combination -hreal
  have hfin : kap k * ((∫ η : S2, ‖pwb k η y + farG k g η‖ ^ 2 ∂sigma2 : ℝ) : ℂ) =
      kap k * ((4 * π : ℝ) : ℂ) + (U y - conj (U y)) := by
    rw [hS]; linear_combination hA + hB2 + hB3 + hE
  have him := congrArg Complex.im hfin
  set S : ℝ := ∫ η : S2, ‖pwb k η y + farG k g η‖ ^ 2 ∂sigma2
  have q1 : (kap k * (S : ℂ)).im = k / (8 * π ^ 2) * S := kap_im k S
  have q2 : (kap k * ((4 * π : ℝ) : ℂ)).im = k / (8 * π ^ 2) * (4 * π) := kap_im k _
  rw [q1, Complex.add_im, q2, Complex.sub_im, Complex.conj_im] at him
  have hpi := Real.pi_ne_zero
  have r1 : k / (8 * π ^ 2) * (4 * π) = 2 * (k / (4 * π)) := by field_simp; ring
  have r2 : k / (16 * π ^ 2) * S = k / (8 * π ^ 2) * S / 2 := by field_simp; ring
  rw [r2, him, r1]; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.rellich_src
#print axioms PaperVerify.IM8.flux_id
