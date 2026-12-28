import PaperVerify.IM8SmpUpper
import PaperVerify.IM8SmpBump

/-!
# th:sample, second half of Step 3: the spatial lower bound (Borsuk–Ulam as a hypothesis) and the full theorem

* `BorsukUlam`: the classical theorem, not in Mathlib, taken as an explicit hypothesis;
* **`Setup.smp_space`**: for any list of `m` points and any `ε ≥ 0`, `ℜ_t(Z,ε) ≥ c m^{−(s−t)/3}`;
* **`Setup.th_sample`**: upper and lower bounds combined.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction SchwartzMap

namespace PaperVerify.IM8

/-- Statement of the **Borsuk–Ulam theorem**. -/
def BorsukUlam : Prop := ∀ (n : ℕ) (f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)),
  Continuous f → ∃ x, f x = f (-x)

/-- `m` complex data agree at a pair of antipodal points. -/
theorem bu_pairs (hBU : BorsukUlam) {m : ℕ} {P : Type*} [TopologicalSpace P]
    {Q : sphere (0 : EuclideanSpace ℝ (Fin (m * 2 + 1))) 1 → P} (hQ : Continuous Q) {g : P → Fin m → ℂ}
    (hg : ∀ i, Continuous fun q => g q i) : ∃ a, ∀ i, g (Q a) i = g (Q (-a)) i := by
  set J : P → EuclideanSpace ℝ (Fin (m * 2)) := fun q => WithLp.toLp 2 fun k =>
    if (finProdFinEquiv.symm k).2 = 0 then (g q (finProdFinEquiv.symm k).1).re else (g q (finProdFinEquiv.symm k).1).im
  have hJ : Continuous J := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    by_cases hk : (finProdFinEquiv.symm k).2 = 0
    · simp only [hk, if_true]; exact Complex.continuous_re.comp (hg _)
    · simp only [hk, if_false]; exact Complex.continuous_im.comp (hg _)
  obtain ⟨a, ha⟩ := hBU (m * 2) (fun a => J (Q a)) (hJ.comp hQ)
  have h2 : ∀ k, (J (Q a)).ofLp k = (J (Q (-a))).ofLp k := fun k => congrFun (congrArg WithLp.ofLp ha) k
  refine ⟨a, fun i => Complex.ext ?_ ?_⟩
  · have h1 := h2 (finProdFinEquiv (i, 0))
    simpa [J] using h1
  · have h1 := h2 (finProdFinEquiv (i, 1))
    simpa [J] using h1

theorem sph_sum {D : ℕ} (a : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :
    ∑ j, (a : EuclideanSpace ℝ (Fin D)) j ^ 2 = 1 := by
  have h1 : ‖(a : EuclideanSpace ℝ (Fin D))‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
  calc _ = ‖(a : EuclideanSpace ℝ (Fin D))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    _ = 1 := by rw [h1]; norm_num

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- **Odd family of potentials** `a ↦ v_a`, `a ∈ S^{D−1}`. -/
theorem odd_family (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) : ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 1 ≤ D →
      ∃ Q : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 → S.KK, Continuous Q ∧ (∀ a, Q a ∈ S.KP) ∧
        ∀ a, 2 * (c * (D : ℝ) ^ (-(S.s - t) / 3)) ≤ hsN t (fun x => (Q a).1 x - (Q (-a)).1 x) := by
  classical
  obtain ⟨r1, hr1, hr1K⟩ := Metric.isOpen_iff.mp isOpen_interior _ h0
  have hrK : ball (0 : E3) r1 ⊆ S.K := hr1K.trans interior_subset
  set r0 := min (r1 / 2) 1
  have hr0 : 0 < r0 := lt_min (by positivity) one_pos
  have hr0K : closedBall (0 : E3) r0 ⊆ S.K :=
    (closedBall_subset_ball (by have := min_le_left (r1 / 2) 1; simp only [r0]; linarith)).trans hrK
  obtain ⟨Cn, ct, ch, hCn, hct, hch, hpack⟩ := pack hr0 (min_le_right _ _)
  set p := S.s - t
  have hp : 0 < p := by simp only [p]; linarith
  have hctt := hct t ht
  set γ := S.M / (Real.sqrt (Cn n) + 1)
  have hγ : 0 < γ := by positivity
  have hγM : γ * Real.sqrt (Cn n) ≤ S.M := by
    have h1 : γ * (Real.sqrt (Cn n) + 1) = S.M := by simp only [γ]; field_simp
    nlinarith
  refine ⟨γ * Real.sqrt (ct t) * ch ^ p, by positivity, fun D hD => ?_⟩
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨h, φ, hh, hh1, hhD, φr, φ0, hφ⟩ := hpack D hD
  set lm := γ * h ^ S.s
  have hlm : 0 < lm := by positivity
  set V : EuclideanSpace ℝ (Fin D) → 𝓢(E3, ℂ) := fun a => ((lm : ℝ) : ℂ) • ∑ j, ((a j : ℝ) : ℂ) • φ j
  have hVval : ∀ a x, V a x = ((lm : ℝ) : ℂ) * ∑ j, ((a j : ℝ) : ℂ) * φ j x := fun a x => by
    show ((lm : ℝ) : ℂ) * (∑ j, ((a j : ℝ) : ℂ) • φ j : 𝓢(E3, ℂ)) x = _
    rw [SchwartzMap.sum_apply]; rfl
  have hmem : ∀ a : sphere (0 : EuclideanSpace ℝ (Fin D)) 1,
      ∃ hq : (V a).toBoundedContinuousFunction ∈ KsetR S.K S.s S.M, (⟨_, hq⟩ : S.KK) ∈ S.KP := by
    intro a
    refine (S.mem_KP_iff _).mpr ⟨fun x hx => ?_, fun x => ?_, ?_⟩
    · show V a x = 0
      rw [hVval, Finset.sum_eq_zero fun j _ => by rw [φ0 j x fun h => hx (hr0K h), mul_zero], mul_zero]
    · show (V a x).im = 0
      rw [hVval, Complex.im_ofReal_mul, Complex.im_sum]
      rw [Finset.sum_eq_zero fun j _ => by rw [Complex.im_ofReal_mul, φr, mul_zero], mul_zero]
    · show nW S.s (V a : E3 → ℂ) ≤ _
      rw [nW_schwartz, hsr_smul, hn]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := (hφ _ (sph_sum a)).1 n
      have h2 : lm ^ 2 * (h⁻¹) ^ (2 * n) = γ ^ 2 := by
        have e0 : lm = γ * h ^ n := by simp only [lm]; rw [hn, Real.rpow_natCast]
        have e1 : (γ * h ^ n) ^ 2 * (h⁻¹) ^ (2 * n) = γ ^ 2 * (h * h⁻¹) ^ (2 * n) := by
          rw [mul_pow, mul_pow h]; ring
        rw [e0, e1, mul_inv_cancel₀ hh.ne', one_pow, mul_one]
      calc _ ≤ lm ^ 2 * (Cn n * (h⁻¹) ^ (2 * n)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (lm ^ 2 * (h⁻¹) ^ (2 * n)) * Cn n := by ring
        _ = (γ * Real.sqrt (Cn n)) ^ 2 := by rw [h2, mul_pow, Real.sq_sqrt (hCn n)]
        _ ≤ S.M ^ 2 := pow_le_pow_left₀ (by positivity) hγM 2
  choose hq1 hq2 using hmem
  refine ⟨fun a => ⟨_, hq1 a⟩, ?_, hq2, fun a => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have e1 : ∀ b : EuclideanSpace ℝ (Fin D), (V b).toBoundedContinuousFunction =
        ((lm : ℝ) : ℂ) • ∑ j, ((b j : ℝ) : ℂ) • (φ j).toBoundedContinuousFunction := by
      intro b
      refine BoundedContinuousFunction.ext fun x => ?_
      show V b x = ((lm : ℝ) : ℂ) * (∑ j, ((b j : ℝ) : ℂ) • (φ j).toBoundedContinuousFunction : E3 →ᵇ ℂ) x
      rw [hVval, BoundedContinuousFunction.sum_apply]; rfl
    have e2 : Continuous fun b : EuclideanSpace ℝ (Fin D) => (V b).toBoundedContinuousFunction := by
      simp_rw [e1]
      have hc : ∀ j : Fin D, Continuous fun b : EuclideanSpace ℝ (Fin D) =>
          ((b j : ℝ) : ℂ) • (φ j).toBoundedContinuousFunction := fun j => by
        have h1 : Continuous fun b : EuclideanSpace ℝ (Fin D) => ((b j : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
        exact h1.smul continuous_const
      have hs : Continuous fun b : EuclideanSpace ℝ (Fin D) =>
          ∑ j, ((b j : ℝ) : ℂ) • (φ j).toBoundedContinuousFunction := continuous_finsetSum _ fun j _ => hc j
      exact hs.const_smul ((lm : ℝ) : ℂ)
    exact e2.comp continuous_subtype_val
  · have e1 : (fun x => V a x - V (-(a : EuclideanSpace ℝ (Fin D))) x) =
        (((2 * lm : ℝ) : ℂ) • ∑ j, (((a : EuclideanSpace ℝ (Fin D)) j : ℝ) : ℂ) • φ j : 𝓢(E3, ℂ)) := by
      funext x
      show _ = ((2 * lm : ℝ) : ℂ) * (∑ j, (((a : EuclideanSpace ℝ (Fin D)) j : ℝ) : ℂ) • φ j : 𝓢(E3, ℂ)) x
      rw [hVval, hVval, SchwartzMap.sum_apply]
      have e2 : ∑ j, (((-(a : EuclideanSpace ℝ (Fin D))) j : ℝ) : ℂ) * φ j x =
          -∑ j, (((a : EuclideanSpace ℝ (Fin D)) j : ℝ) : ℂ) * φ j x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        show ((-(a : EuclideanSpace ℝ (Fin D)) j : ℝ) : ℂ) * φ j x = _
        push_cast; ring
      rw [e2]
      show _ = ((2 * lm : ℝ) : ℂ) * ∑ j, (((a : EuclideanSpace ℝ (Fin D)) j : ℝ) : ℂ) * φ j x
      push_cast; ring
    show _ ≤ hsN t (fun x => V a x - V (-(a : EuclideanSpace ℝ (Fin D))) x)
    rw [e1, hsN_schwartz, hsr_smul]
    apply Real.le_sqrt_of_sq_le
    have h1 := (hφ _ (sph_sum a)).2 t ht
    have h2 : ch ^ p * (D : ℝ) ^ (-p / 3) ≤ h ^ p := by
      have h4 := Real.rpow_le_rpow (by positivity) hhD hp.le
      rw [Real.mul_rpow hch.le (by positivity), ← Real.rpow_mul (by linarith)] at h4
      have e3 : -(1 / 3) * p = -p / 3 := by ring
      rwa [e3] at h4
    have h5 : (γ * Real.sqrt (ct t) * h ^ p) ^ 2 = lm ^ 2 * (ct t * (h⁻¹) ^ (2 * t)) := by
      have e4 : h ^ p = h ^ S.s * (h⁻¹) ^ t := by
        rw [Real.inv_rpow hh.le, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]; rfl
      have e5 : (h⁻¹) ^ (2 * t) = ((h⁻¹) ^ t) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      rw [e4, e5, mul_pow, mul_pow γ, Real.sq_sqrt hctt.le]; simp only [lm]; ring
    calc (2 * (γ * Real.sqrt (ct t) * ch ^ p * (D : ℝ) ^ (-p / 3))) ^ 2 =
          4 * (γ * Real.sqrt (ct t) * (ch ^ p * (D : ℝ) ^ (-p / 3))) ^ 2 := by ring
      _ ≤ 4 * (γ * Real.sqrt (ct t) * h ^ p) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left h2 (by positivity)) 2) (by norm_num)
      _ = (2 * lm) ^ 2 * (ct t * (h⁻¹) ^ (2 * t)) := by rw [h5]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- Two potentials with the same data give a lower bound for the risk. -/
theorem risk_of_pair {t : ℝ} (hts : t ≤ S.s) (ht : 0 ≤ t) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : S.KK → Y} {q1 q2 : S.KK} (h1 : q1 ∈ S.KP) (h2 : q2 ∈ S.KP) (hA : A q1 = A q2) {x e : ℝ} (he : 0 ≤ e)
    (hx : 2 * x ≤ hsN t (fun y => q1.1 y - q2.1 y)) :
    ENNReal.ofReal x ≤ minimaxRisk (emb hts '' S.KP) (Function.extend (emb hts) A 0) e := by
  have hinj := emb_inj (S := S) hts ht
  refine le_trans ?_ (half_invMod_le_risk _ _ _)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  refine le_trans ?_ (le_invMod (mem_image_of_mem _ h1) (mem_image_of_mem _ h2)
    (by rw [hinj.extend_apply, hinj.extend_apply, hA, sub_self, norm_zero]; positivity))
  have e2 : ∀ A : ℝ, ENNReal.ofReal A * 2 = ENNReal.ofReal (A * 2) := fun A => by
    rw [ENNReal.ofReal_mul' (by norm_num)]; norm_num
  rw [emb_sub, e2]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Spatial lower bound**. -/
theorem smp_space (hBU : BorsukUlam) (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (_ : 1 ≤ m) (z : Fin m → S.Γ × S.Γ) (e : ℝ), 0 ≤ e →
      ENNReal.ofReal (c * (m : ℝ) ^ (-(S.s - t) / 3)) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) e ∧
      ENNReal.ofReal (c * (m : ℝ) ^ (-(S.s - t) / 3)) ≤
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) e := by
  obtain ⟨c, hc, hfam⟩ := odd_family h0 hn hM ht hts
  set p := S.s - t
  have hp : 0 < p := by simp only [p]; linarith
  refine ⟨c * 3 ^ (-p / 3), by positivity, fun m hm z e he => ?_⟩
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨Q, hQc, hQK, hsep⟩ := hfam (m * 2 + 1) (by omega)
  have hx : ∀ a, 2 * (c * 3 ^ (-p / 3) * (m : ℝ) ^ (-p / 3)) ≤ hsN t (fun x => (Q a).1 x - (Q (-a)).1 x) := by
    intro a
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le_two) (hsep a)
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by linarith)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)) hc.le
    push_cast; linarith
  constructor
  · obtain ⟨q1, q2, k1, k2, k3, k4⟩ : ∃ q1 q2 : S.KK, q1 ∈ S.KP ∧ q2 ∈ S.KP ∧ dMZ z q1 = dMZ z q2 ∧
        2 * (c * 3 ^ (-p / 3) * (m : ℝ) ^ (-p / 3)) ≤ hsN t (fun x => q1.1 x - q2.1 x) := by
      have hg : ∀ i, Continuous fun q : S.KK => ((S.MΓ q (z i) : ℝ) : ℂ) := fun i =>
        Complex.continuous_ofReal.comp (((continuous_const.add (WΓ_eval_cont (z i))).norm).sub continuous_const)
      obtain ⟨a, ha⟩ := bu_pairs hBU hQc (g := fun q i => ((S.MΓ q (z i) : ℝ) : ℂ)) hg
      have hA : dMZ z (Q a) = dMZ z (Q (-a)) := by
        have h1 : (fun i => S.MΓ (Q a) (z i)) = fun i => S.MΓ (Q (-a)) (z i) :=
          funext fun i => Complex.ofReal_injective (ha i)
        show WithLp.toLp 2 (fun i => S.MΓ (Q a) (z i)) = WithLp.toLp 2 (fun i => S.MΓ (Q (-a)) (z i))
        rw [h1]
      exact ⟨Q a, Q (-a), hQK a, hQK (-a), hA, hx a⟩
    exact risk_of_pair (A := dMZ z) hts.le ht k1 k2 k3 he k4
  · obtain ⟨q1, q2, k1, k2, k3, k4⟩ : ∃ q1 q2 : S.KK, q1 ∈ S.KP ∧ q2 ∈ S.KP ∧ dCZ z q1 = dCZ z q2 ∧
        2 * (c * 3 ^ (-p / 3) * (m : ℝ) ^ (-p / 3)) ≤ hsN t (fun x => q1.1 x - q2.1 x) := by
      obtain ⟨a, ha⟩ := bu_pairs hBU hQc (g := fun q i => S.WΓ q (z i)) fun i => WΓ_eval_cont (z i)
      have hA : dCZ z (Q a) = dCZ z (Q (-a)) := by
        have h1 : (fun i => S.WΓ (Q a) (z i)) = fun i => S.WΓ (Q (-a)) (z i) := funext ha
        show WithLp.toLp 2 (fun i => S.WΓ (Q a) (z i)) = WithLp.toLp 2 (fun i => S.WΓ (Q (-a)) (z i))
        rw [h1]
      exact ⟨Q a, Q (-a), hQK a, hQK (-a), hA, hx a⟩
    exact risk_of_pair (A := dCZ z) hts.le ht k1 k2 k3 he k4

/-- **th:sample, general observation set** (Borsuk–Ulam as a hypothesis). `Z` is a list of `m` distinct points
of `U`; the same design works for both observations. -/
theorem th_sample (hBU : BorsukUlam) (X : S.ExtR) (hσ : SurfDens σ) {U : Set (S.Γ × S.Γ)} (hU : MeasurableSet U)
    (hUX : U ⊆ OffDiag S.Γ) (hUpos : 0 < (σ.prod σ) U) (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n)
    (hM : 0 < S.M) {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (∀ (z : Fin m → S.Γ × S.Γ) (ε : ℝ), 0 ≤ ε → ε ≤ Real.exp (-1) →
        ENNReal.ofReal (c * max ((m : ℝ) ^ (-(S.s - t) / 3)) (Real.log (1 / ε) ^ (-(S.s - t)))) ≤
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * ε) ∧
        ENNReal.ofReal (c * max ((m : ℝ) ^ (-(S.s - t) / 3)) (Real.log (1 / ε) ^ (-(S.s - t)))) ≤
          minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * ε)) ∧
      ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ i, z i ∈ U) ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ Real.exp (-1) →
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dMZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 4)) (Real.log (1 / ε) ^ (-(S.s - t)))) ∧
        minimaxRisk (emb hts.le '' S.KP) (Function.extend (emb hts.le) (dCZ z) 0) (Real.sqrt m * ε) ≤
          ENNReal.ofReal (C * max ((m : ℝ) ^ (-(S.s - t) / 4)) (Real.log (1 / ε) ^ (-(S.s - t)))) := by
  obtain ⟨c1, hc1, h1⟩ := smp_space hBU h0 hn hM ht hts
  obtain ⟨c2, hc2, h2⟩ := smp_noise h0 hn hM ht hts
  obtain ⟨qp, _, e1, _⟩ := examples_KP h0 hn hM
  obtain ⟨C, hC, h3⟩ := smp_upper X hσ hU hUX hUpos ⟨qp 0, (e1 0).1⟩ ht hts
  refine ⟨min c1 c2, C, lt_min hc1 hc2, hC, fun m hm => ⟨fun z ε hε hε1 => ?_, h3 m hm⟩⟩
  have hp : 0 < S.s - t := by linarith
  have hm0 : 0 < (m : ℝ) ^ (-(S.s - t) / 3) := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  have hmin : 0 < min c1 c2 := lt_min hc1 hc2
  have a1 := h1 m hm z (Real.sqrt m * ε) (by positivity)
  have b1 : min c1 c2 * (m : ℝ) ^ (-(S.s - t) / 3) ≤ c1 * (m : ℝ) ^ (-(S.s - t) / 3) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hm0.le
  rcases le_total (Real.log (1 / ε) ^ (-(S.s - t))) ((m : ℝ) ^ (-(S.s - t) / 3)) with hle | hle
  · rw [max_eq_left hle]
    exact ⟨(ENNReal.ofReal_le_ofReal b1).trans a1.1, (ENNReal.ofReal_le_ofReal b1).trans a1.2⟩
  · rw [max_eq_right hle]
    rcases hε.eq_or_lt with h4 | h4
    · exfalso
      rw [← h4, div_zero, Real.log_zero, Real.zero_rpow (by linarith)] at hle
      linarith
    · have a2 := h2 m z ε h4 hε1
      have b2 : min c1 c2 * Real.log (1 / ε) ^ (-(S.s - t)) ≤ c2 * Real.log (1 / ε) ^ (-(S.s - t)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (hm0.le.trans hle)
      exact ⟨(ENNReal.ofReal_le_ofReal b2).trans a2.1, (ENNReal.ofReal_le_ofReal b2).trans a2.2⟩

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.smp_space
#print axioms PaperVerify.IM8.Setup.th_sample
