import PaperVerify.IM8Size

/-!
# th:sample, Step 3: small disjoint bumps

`φ_{c,h}(x) = h^{−3/2}ψ((x−c)/h)`.
* `DN_add`, `hsr_sum`: `‖Σa_jφ_j‖²_{H^n} = Σa_j²‖φ_j‖²_{H^n}` for disjoint supports (`n` a natural number);
* `bump_bd`: `‖φ_{c,h}‖²_{H^n} ≤ C_n h^{−2n}`, `‖φ_{c,h}‖²_{H¹} ≥ c h^{−2}`;
* **`pack`**: `D` bumps in a small ball, `h ≥ c D^{−1/3}`, uniformly in `a ∈ S^{D−1}`:
  `‖Σa_jφ_j‖²_{H^n} ≤ C_nh^{−2n}`, `‖Σa_jφ_j‖²_{H^t} ≥ c_th^{−2t}` (any real `t ≥ 0`).
The paper interpolates between `H^t`, `H^s` and `H^{2s}`; here `lower_of_convex` is used (orders 0, 1, 2).
-/

open MeasureTheory SchwartzMap Metric Set LineDeriv
open scoped Real ContDiff Topology FourierTransform

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem ts_line (f : 𝓢(R3, ℂ)) (m : R3) : tsupport (∂_{m} f : 𝓢(R3, ℂ)) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport f)
  by_contra hc
  refine hx ?_
  show (∂_{m} f : 𝓢(R3, ℂ)) x = 0
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport fun h => hc (tsupport_fderiv_subset ℝ h)
  rw [this]; rfl

theorem DN_add (n : ℕ) : ∀ f g : 𝓢(R3, ℂ), Disjoint (tsupport f) (tsupport g) → DN n (f + g) = DN n f + DN n g := by
  induction n with
  | zero =>
    intro f g h
    simp only [DN]
    rw [← integral_add (sq_integrable f) (sq_integrable g)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ‖f x + g x‖ ^ 2 = ‖f x‖ ^ 2 + ‖g x‖ ^ 2
    by_cases hx : x ∈ tsupport f
    · have : g x = 0 := image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp h hx)
      rw [this]; simp
    · have : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [this]; simp
  | succ n ih =>
    intro f g h
    simp only [DN]
    rw [ih f g h]
    have : ∀ i, DN n (∂_{stdOrthonormalBasis ℝ R3 i} (f + g) : 𝓢(R3, ℂ)) =
        DN n (∂_{stdOrthonormalBasis ℝ R3 i} f : 𝓢(R3, ℂ)) + DN n (∂_{stdOrthonormalBasis ℝ R3 i} g : 𝓢(R3, ℂ)) := fun i => by
      rw [LineDeriv.lineDerivOp_add]
      exact ih _ _ (h.mono (ts_line f _) (ts_line g _))
    simp_rw [this]
    rw [Finset.sum_add_distrib]; ring

theorem hsr_DN (n : ℕ) (f : 𝓢(R3, ℂ)) : hsr n f = DN n f := by rw [hsr_nat, hsq_eq_DN]

theorem ts_smul (a : ℂ) (f : 𝓢(R3, ℂ)) : tsupport (a • f : 𝓢(R3, ℂ)) ⊆ tsupport f := by
  refine closure_mono fun x hx => ?_
  rw [Function.mem_support] at hx ⊢
  intro h; exact hx (by show a * f x = 0; rw [h, mul_zero])

theorem hsr_sum {ι : Type*} [DecidableEq ι] (n : ℕ) (φ : ι → 𝓢(R3, ℂ)) (a : ι → ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport (φ i)) (tsupport (φ j))) (s : Finset ι) :
    hsr n (∑ j ∈ s, ((a j : ℝ) : ℂ) • φ j) = ∑ j ∈ s, a j ^ 2 * hsr n (φ j) ∧
      tsupport (∑ j ∈ s, ((a j : ℝ) : ℂ) • φ j : 𝓢(R3, ℂ)) ⊆ ⋃ j ∈ s, tsupport (φ j) := by
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · simp only [Finset.sum_empty]
      have : (0 : 𝓢(R3, ℂ)) = ((0 : ℝ) : ℂ) • (0 : 𝓢(R3, ℂ)) := by simp
      rw [this, hsr_smul]; ring
    · simp only [Finset.sum_empty]
      intro x hx
      have : tsupport ((0 : 𝓢(R3, ℂ)) : R3 → ℂ) = ∅ := by
        rw [tsupport_eq_empty_iff]; rfl
      rw [this] at hx; exact hx.elim
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hdis : Disjoint (tsupport (((a i : ℝ) : ℂ) • φ i : 𝓢(R3, ℂ)))
        (tsupport (∑ j ∈ s, ((a j : ℝ) : ℂ) • φ j : 𝓢(R3, ℂ))) := by
      refine Disjoint.mono (ts_smul _ _) h2 ?_
      rw [Set.disjoint_iUnion₂_right]
      exact fun j hj => hd i j fun h => hi (h ▸ hj)
    constructor
    · rw [hsr_DN, DN_add n _ _ hdis, ← hsr_DN, ← hsr_DN, h1, hsr_smul]
    · refine (tsupport_add _ _).trans ?_
      rw [Finset.set_biUnion_insert]
      exact union_subset_union (ts_smul _ _) h2

/-! ### A single bump -/

/-- The basic bump. -/
noncomputable def b0 : ContDiffBump (0 : R3) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩

noncomputable def bfun (h : ℝ) (c : R3) (x : R3) : ℝ := h ^ (-(3 / 2) : ℝ) * b0 (h⁻¹ • (x - c))

theorem bfun_smooth (h : ℝ) (c : R3) : ContDiff ℝ ∞ (bfun h c) :=
  contDiff_const.mul (b0.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul h⁻¹))

theorem bfun_supp {h : ℝ} (hh : 0 < h) {c x : R3} (hx : x ∉ closedBall c (h / 3)) : bfun h c x = 0 := by
  unfold bfun
  rw [b0.zero_of_le_dist, mul_zero]
  rw [mem_closedBall, not_le, dist_eq_norm] at hx
  show (1 / 3 : ℝ) ≤ dist (h⁻¹ • (x - c)) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), le_inv_mul_iff₀ hh]
  linarith

theorem bfun_cs {h : ℝ} (hh : 0 < h) (c : R3) : HasCompactSupport (bfun h c) :=
  HasCompactSupport.intro (isCompact_closedBall c (h / 3)) fun _ hx => bfun_supp hh hx

/-- As a Schwartz function. -/
noncomputable def bS {h : ℝ} (hh : 0 < h) (c : R3) : 𝓢(R3, ℂ) :=
  ((bfun_cs hh c).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (bfun_smooth h c))

theorem bS_apply {h : ℝ} (hh : 0 < h) (c x : R3) : bS hh c x = ((bfun h c x : ℝ) : ℂ) := rfl

theorem bS_ts {h : ℝ} (hh : 0 < h) (c : R3) : tsupport (bS hh c) ⊆ closedBall c (h / 3) :=
  closure_minimal (fun x hx => by
    by_contra hc
    exact hx (by show bS hh c x = 0; rw [bS_apply, bfun_supp hh hc, Complex.ofReal_zero])) isClosed_closedBall

theorem rp3 {h : ℝ} (hh : 0 < h) : (h ^ (-(3 / 2) : ℝ)) ^ 2 * h ^ 3 = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_natCast, ← Real.rpow_add hh]
  norm_num

theorem scale_int {h : ℝ} (hh : 0 < h) (c : R3) (F : R3 → ℝ) :
    ∫ x, F (h⁻¹ • (x - c)) = h ^ 3 * ∫ x, F x := by
  rw [integral_sub_right_eq_self (fun x => F (h⁻¹ • x)) c, Measure.integral_comp_inv_smul_of_nonneg volume F hh.le]
  simp

theorem bump_up (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ) (hh : 0 < h) (_ : h ≤ 1) (c : R3),
    hsr n (bS hh c) ≤ C * (h⁻¹) ^ (2 * n) := by
  have hb : ContDiff ℝ ∞ (b0 : R3 → ℝ) := b0.contDiff
  have hB : ∀ k : ℕ, ∃ B, 0 ≤ B ∧ ∀ x, ‖iteratedFDeriv ℝ k (b0 : R3 → ℝ) x‖ ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := (b0.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
      (hb.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    exact ⟨B, (norm_nonneg _).trans (hB 0), hB⟩
  choose B hB0 hB using hB
  set A := ∑ k ∈ Finset.range (n + 1), B k
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => hB0 k
  refine ⟨(1 + (Module.finrank ℝ R3 : ℝ)) ^ n * (A ^ 2 * volume.real (closedBall (0 : R3) (1 / 3))), by positivity,
    fun h hh hh1 c => ?_⟩
  have h1 : 1 ≤ h⁻¹ := (one_le_inv₀ hh).mpr hh1
  set p := h ^ (-(3 / 2) : ℝ)
  have hp : 0 < p := Real.rpow_pos_of_pos hh _
  rw [hsr_nat]
  refine (hsq_le_of_deriv (isCompact_closedBall c (h / 3)) (A := p * (A * h⁻¹ ^ n)) (by positivity) n (bS hh c)
    (fun x hx => by rw [bS_apply, bfun_supp hh hx, Complex.ofReal_zero]) fun k hk x => ?_).trans (le_of_eq ?_)
  · have hof : ‖Complex.ofRealCLM‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
      rw [one_mul, Complex.ofRealCLM_apply, Complex.norm_real]
    have hg : ContDiff ℝ ∞ fun y : R3 => b0 (h⁻¹ • y) := hb.comp (contDiff_id.const_smul h⁻¹)
    have e1 : iteratedFDeriv ℝ k (bfun h c) x = p • iteratedFDeriv ℝ k (fun x => b0 (h⁻¹ • (x - c))) x := by
      have hgc : ContDiff ℝ ∞ fun x : R3 => b0 (h⁻¹ • (x - c)) :=
        hb.comp ((contDiff_id.sub contDiff_const).const_smul h⁻¹)
      exact iteratedFDeriv_const_smul_apply (a := p) (hgc.of_le (by exact_mod_cast le_top)).contDiffAt
    have e2 : iteratedFDeriv ℝ k (fun x => b0 (h⁻¹ • (x - c))) x = iteratedFDeriv ℝ k (fun y => b0 (h⁻¹ • y)) (x - c) :=
      iteratedFDeriv_comp_sub (f := fun y => b0 (h⁻¹ • y)) k c x
    have e3 : iteratedFDeriv ℝ k (fun y => b0 (h⁻¹ • y)) (x - c) = h⁻¹ ^ k • iteratedFDeriv ℝ k b0 (h⁻¹ • (x - c)) :=
      congrFun (iteratedFDeriv_comp_const_smul (i := k) h⁻¹ (hb.of_le (by exact_mod_cast le_top))) (x - c)
    calc ‖iteratedFDeriv ℝ k (bS hh c) x‖ ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ k (bfun h c) x‖ :=
          Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (bfun_smooth h c).contDiffAt (by exact_mod_cast le_top)
      _ ≤ 1 * ‖iteratedFDeriv ℝ k (bfun h c) x‖ := mul_le_mul_of_nonneg_right hof (norm_nonneg _)
      _ = p * (h⁻¹ ^ k * ‖iteratedFDeriv ℝ k b0 (h⁻¹ • (x - c))‖) := by
          rw [one_mul, e1, e2, e3, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
            abs_of_pos (by positivity)]
      _ ≤ p * (h⁻¹ ^ n * A) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ h1 hk) ((hB k _).trans ?_)
            (norm_nonneg _) (by positivity)) hp.le
          exact Finset.single_le_sum (f := B) (fun i _ => hB0 i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      _ = _ := by ring
  · have hv : volume.real (closedBall c (h / 3)) = h ^ 3 * volume.real (closedBall (0 : R3) (1 / 3)) := by
      have e : h / 3 = h * (1 / 3) := by ring
      rw [e, measureReal_def, Measure.addHaar_closedBall_mul volume c hh.le (by norm_num), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      simp [measureReal_def]
    rw [hv]
    have h3 := rp3 hh
    calc _ = (1 + (Module.finrank ℝ R3 : ℝ)) ^ n * (A ^ 2 * volume.real (closedBall (0 : R3) (1 / 3))) *
          (h⁻¹ ^ n) ^ 2 * (p ^ 2 * h ^ 3) := by ring
      _ = _ := by rw [h3, ← pow_mul]; ring

theorem bump_low : ∃ c1 : ℝ, 0 < c1 ∧ ∀ (h : ℝ) (hh : 0 < h) (c : R3), c1 * (h⁻¹) ^ 2 ≤ hsr 1 (bS hh c) := by
  have hb : ContDiff ℝ ∞ (b0 : R3 → ℝ) := b0.contDiff
  have hbd : Differentiable ℝ (b0 : R3 → ℝ) := hb.differentiable (by simp)
  set e := fun i => stdOrthonormalBasis ℝ R3 i
  set G : R3 → ℝ := fun x => ∑ i, (fderiv ℝ (b0 : R3 → ℝ) x (e i)) ^ 2
  have hGc : Continuous G := continuous_finsetSum _ fun i _ =>
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hG0 : ∀ x, 0 ≤ G x := fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hGs : HasCompactSupport G := HasCompactSupport.intro b0.hasCompactSupport fun x hx => by
    have : fderiv ℝ (b0 : R3 → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport fun hh => hx (tsupport_fderiv_subset ℝ hh)
    simp [G, this]
  -- `b0` is not constant
  have hne : ∃ x, G x ≠ 0 := by
    by_contra hc
    push Not at hc
    have hz : ∀ x, fderiv ℝ (b0 : R3 → ℝ) x = 0 := by
      intro x
      have h1 : ∀ i, fderiv ℝ (b0 : R3 → ℝ) x (e i) = 0 := fun i => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (fderiv ℝ (b0 : R3 → ℝ) x (e i))).mp (hc x) i
          (Finset.mem_univ i)
        exact pow_eq_zero_iff two_ne_zero |>.mp this
      ext v
      rw [← (stdOrthonormalBasis ℝ R3).sum_repr v, map_sum]
      simp only [map_smul]
      exact Finset.sum_eq_zero fun i _ => by rw [show fderiv ℝ (b0 : R3 → ℝ) x (stdOrthonormalBasis ℝ R3 i) = 0 from h1 i, smul_zero]
    have h2 := is_const_of_fderiv_eq_zero hbd hz 0 (EuclideanSpace.single 0 1)
    rw [b0.one_of_mem_closedBall (mem_closedBall_self (by norm_num [b0])), b0.zero_of_le_dist] at h2
    · norm_num at h2
    · show (1 / 3 : ℝ) ≤ dist _ _
      rw [dist_zero_right]; simp; norm_num
  obtain ⟨x0, hx0⟩ := hne
  have hI : 0 < ∫ x, G x := hGc.integral_pos_of_hasCompactSupport_nonneg_nonzero hGs hG0 hx0
  refine ⟨∫ x, G x, hI, fun h hh c => ?_⟩
  set p := h ^ (-(3 / 2) : ℝ)
  set f := bS hh c
  have hD : ∀ i x, ‖(∂_{e i} f : 𝓢(R3, ℂ)) x‖ ^ 2 =
      p ^ 2 * h⁻¹ ^ 2 * (fderiv ℝ (b0 : R3 → ℝ) (h⁻¹ • (x - c)) (e i)) ^ 2 := by
    intro i x
    have d1 : HasFDerivAt (fun x : R3 => h⁻¹ • (x - c)) (h⁻¹ • ContinuousLinearMap.id ℝ R3) x :=
      ((hasFDerivAt_id x).sub_const c).const_smul h⁻¹
    have d2 := (hbd (h⁻¹ • (x - c))).hasFDerivAt.comp x d1
    have d3 := d2.const_mul p
    have d4 := Complex.ofRealCLM.hasFDerivAt.comp x d3
    have d5 : HasFDerivAt f _ x := d4
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, d5.fderiv]
    show ‖((p * (fderiv ℝ (b0 : R3 → ℝ) (h⁻¹ • (x - c)) (h⁻¹ • e i)) : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, map_smul, smul_eq_mul]; ring
  have h1 : hsr 1 f = DN 1 f := by simpa using hsr_DN 1 f
  rw [h1]
  simp only [DN]
  have h2 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h3 : ∑ i, ∫ x, ‖(∂_{e i} f : 𝓢(R3, ℂ)) x‖ ^ 2 = (∫ x, G x) * h⁻¹ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => sq_integrable _]
    have e1 : ∀ x, ∑ i, ‖(∂_{e i} f : 𝓢(R3, ℂ)) x‖ ^ 2 = p ^ 2 * h⁻¹ ^ 2 * G (h⁻¹ • (x - c)) := fun x => by
      simp_rw [hD]; rw [← Finset.mul_sum]
    simp_rw [e1]
    rw [integral_const_mul, scale_int hh c G]
    calc _ = (p ^ 2 * h ^ 3) * ((∫ x, G x) * h⁻¹ ^ 2) := by ring
      _ = _ := by rw [rp3 hh, one_mul]
  linarith

/-! ### Packing -/

/-- Lattice centers. -/
noncomputable def ctr (h : ℝ) {P : ℕ} (k : Fin 3 → Fin P) : R3 := WithLp.toLp 2 fun i => h * (k i : ℕ)

theorem ctr_dist {h : ℝ} (hh : 0 < h) {P : ℕ} {k l : Fin 3 → Fin P} (hkl : k ≠ l) : h ≤ dist (ctr h k) (ctr h l) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hkl
  rw [dist_eq_norm]
  refine le_trans ?_ (PiLp.norm_apply_le (ctr h k - ctr h l) i)
  show h ≤ ‖h * ((k i : ℕ) : ℝ) - h * ((l i : ℕ) : ℝ)‖
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos hh]
  refine le_mul_of_one_le_right hh.le ?_
  have h1 : ((k i : ℕ) : ℤ) - (l i : ℕ) ≠ 0 := by
    rw [sub_ne_zero]; exact fun h => hi (Fin.ext (by exact_mod_cast h))
  have h2 : (1 : ℤ) ≤ |((k i : ℕ) : ℤ) - (l i : ℕ)| := Int.one_le_abs h1
  rw [Real.norm_eq_abs]; exact_mod_cast h2

theorem ctr_norm {h : ℝ} (hh : 0 < h) {P : ℕ} (k : Fin 3 → Fin P) : ‖ctr h k‖ ≤ 2 * (h * P) := by
  have hP : ∀ i, ‖ctr h k i‖ ≤ h * P := fun i => by
    show ‖h * ((k i : ℕ) : ℝ)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hh, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (k i).2.le) hh.le
  have h0 : 0 ≤ h * P := by positivity
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ i, ‖ctr h k i‖ ^ 2 ≤ ∑ _i : Fin 3, (h * P) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hP i) 2
    _ = 3 * (h * P) ^ 2 := by simp
    _ ≤ _ := by nlinarith

/-- **Packing**. -/
theorem pack {r0 : ℝ} (hr0 : 0 < r0) (hr1 : r0 ≤ 1) :
    ∃ (Cn : ℕ → ℝ) (ct : ℝ → ℝ) (ch : ℝ), (∀ n, 0 ≤ Cn n) ∧ (∀ t, 0 ≤ t → 0 < ct t) ∧ 0 < ch ∧
      ∀ D : ℕ, 1 ≤ D → ∃ (h : ℝ) (φ : Fin D → 𝓢(R3, ℂ)), 0 < h ∧ h ≤ 1 ∧ ch * (D : ℝ) ^ (-(1 / 3) : ℝ) ≤ h ∧
        (∀ j x, (φ j x).im = 0) ∧ (∀ j x, x ∉ closedBall (0 : R3) r0 → φ j x = 0) ∧
        ∀ a : Fin D → ℝ, ∑ j, a j ^ 2 = 1 →
          (∀ n : ℕ, hsr n (∑ j, ((a j : ℝ) : ℂ) • φ j) ≤ Cn n * (h⁻¹) ^ (2 * n)) ∧
          ∀ t : ℝ, 0 ≤ t → ct t * (h⁻¹) ^ (2 * t) ≤ hsr t (∑ j, ((a j : ℝ) : ℂ) • φ j) := by
  classical
  choose Cn hCn0 hCn using bump_up
  obtain ⟨c1, hc1, hlow⟩ := bump_low
  have hct : ∀ t : ℝ, ∃ c' : ℝ, 0 ≤ t → (0 < c' ∧ ∀ (f : 𝓢(R3, ℂ)) (N : ℝ), 1 ≤ N → hsr 0 f ≤ Cn 0 + Cn 2 + 1 →
      hsr 2 f ≤ (Cn 0 + Cn 2 + 1) * N ^ (4 : ℝ) → c1 * N ^ (2 : ℝ) ≤ hsr 1 f → c' * N ^ (2 * t) ≤ hsr t f) := by
    intro t
    by_cases ht : 0 ≤ t
    · obtain ⟨c', h1, h2⟩ := lower_of_convex hc1 (by have := hCn0 0; have := hCn0 2; linarith : 0 < Cn 0 + Cn 2 + 1) ht
      exact ⟨c', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose ct hct using hct
  refine ⟨Cn, ct, r0 / 6, hCn0, fun t ht => (hct t ht).1, by positivity, fun D hD => ?_⟩
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set y := (D : ℝ) ^ (1 / 3 : ℝ)
  have hy1 : 1 ≤ y := Real.one_le_rpow hDr (by norm_num)
  set P := ⌈y⌉₊
  have hPy : y ≤ P := Nat.le_ceil y
  have hP2 : (P : ℝ) ≤ 2 * y := by have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ y)).le; linarith
  have hPr : (1 : ℝ) ≤ P := hy1.trans hPy
  have hP3 : D ≤ P ^ 3 := by
    have h1 : (D : ℝ) ≤ (P : ℝ) ^ 3 := by
      calc (D : ℝ) = y ^ 3 := by
            simp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (P : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hPy 3
    exact_mod_cast h1
  set h := r0 / (3 * P)
  have hh : 0 < h := by positivity
  have hhP : h * P = r0 / 3 := by simp only [h]; field_simp
  have hh3 : h ≤ r0 / 3 := by
    rw [← hhP]; exact le_mul_of_one_le_right hh.le hPr
  have hh1 : h ≤ 1 := by linarith
  obtain ⟨ι⟩ : Nonempty (Fin D ↪ (Fin 3 → Fin P)) := Function.Embedding.nonempty_of_card_le (by simpa using hP3)
  set φ : Fin D → 𝓢(R3, ℂ) := fun j => bS hh (ctr h (ι j))
  have hdis : ∀ i j, i ≠ j → Disjoint (tsupport (φ i)) (tsupport (φ j)) := by
    intro i j hij
    refine Disjoint.mono (bS_ts hh _) (bS_ts hh _) (closedBall_disjoint_closedBall ?_)
    have := ctr_dist hh (ι.injective.ne hij)
    linarith
  refine ⟨h, φ, hh, hh1, ?_, fun j x => by show (bS hh _ x).im = 0; rw [bS_apply, Complex.ofReal_im], fun j x hx => ?_,
    fun a ha => ?_⟩
  · have e : (D : ℝ) ^ (-(1 / 3) : ℝ) = y⁻¹ := Real.rpow_neg (by positivity) _
    rw [e]
    have : h = r0 / 3 * (P : ℝ)⁻¹ := by simp only [h]; field_simp
    rw [this]
    have h2 : (2 * y)⁻¹ ≤ (P : ℝ)⁻¹ := inv_anti₀ (by linarith) hP2
    calc r0 / 6 * y⁻¹ = r0 / 3 * (2 * y)⁻¹ := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  · show bS hh _ x = 0
    rw [bS_apply, bfun_supp hh, Complex.ofReal_zero]
    intro hc
    refine hx (mem_closedBall_zero_iff.mpr ?_)
    rw [mem_closedBall, dist_eq_norm] at hc
    have h1 := ctr_norm hh (ι j)
    rw [hhP] at h1
    have h2 : ‖x‖ ≤ ‖x - ctr h (ι j)‖ + ‖ctr h (ι j)‖ := by simpa using norm_add_le (x - ctr h (ι j)) (ctr h (ι j))
    linarith
  · have hup : ∀ n : ℕ, hsr n (∑ j, ((a j : ℝ) : ℂ) • φ j) ≤ Cn n * (h⁻¹) ^ (2 * n) := by
      intro n
      rw [(hsr_sum n φ a hdis Finset.univ).1]
      calc _ ≤ ∑ j, a j ^ 2 * (Cn n * (h⁻¹) ^ (2 * n)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hCn n h hh hh1 _) (sq_nonneg _)
        _ = _ := by rw [← Finset.sum_mul, ha, one_mul]
    refine ⟨hup, fun t ht => ?_⟩
    have hN : 1 ≤ h⁻¹ := (one_le_inv₀ hh).mpr hh1
    refine (hct t ht).2 _ h⁻¹ hN ?_ ?_ ?_
    · have h1 := hup 0
      have h2 : hsr 0 (∑ j, ((a j : ℝ) : ℂ) • φ j) ≤ Cn 0 * (h⁻¹) ^ (2 * 0) := by exact_mod_cast h1
      simp only [mul_zero, pow_zero, mul_one] at h2; linarith [hCn0 2]
    · have h1 := hup 2
      have h2 : hsr 2 (∑ j, ((a j : ℝ) : ℂ) • φ j) ≤ Cn 2 * (h⁻¹) ^ (2 * 2) := by exact_mod_cast h1
      have e4 : (h⁻¹) ^ (4 : ℝ) = (h⁻¹) ^ (2 * 2) := by rw [← Real.rpow_natCast]; norm_num
      rw [e4]
      exact h2.trans (mul_le_mul_of_nonneg_right (by linarith [hCn0 0]) (by positivity))
    · have h1 := (hsr_sum 1 φ a hdis Finset.univ).1
      have h1' : hsr 1 (∑ j, ((a j : ℝ) : ℂ) • φ j) = ∑ j, a j ^ 2 * hsr 1 (φ j) := by exact_mod_cast h1
      rw [h1', Real.rpow_two]
      calc c1 * h⁻¹ ^ 2 = ∑ j, a j ^ 2 * (c1 * h⁻¹ ^ 2) := by rw [← Finset.sum_mul, ha, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlow h hh _) (sq_nonneg _)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.pack
