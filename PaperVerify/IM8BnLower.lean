import PaperVerify.IM8SmpLower
import PaperVerify.IM8BnRisk

/-!
# Lower bounds of th:born

* `odd_lin`: the linear form of `odd_family` (`Q(a) = Σ a_j ψ_j`; same construction, also giving the linear
  structure);
* `risk_of_close`: two potentials whose data differ by `≤ 2e` give a lower bound for the risk;
* **`Setup.born_noise`**: for any list of `m` points, `ℜ_t(Z, ε) ≥ c L_ε^{-(s-t)}` (in the paper: `N_p+1` bumps,
  choose `a` with `Π_p v_a = 0`, then use lem:born-rank);
* **`Setup.born_space`**: `ℜ_t(Z, ε) ≥ c m^{-(s-t)/3}` (with Borsuk–Ulam as a hypothesis, as in th:sample).
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal BoundedContinuousFunction SchwartzMap

namespace PaperVerify.IM8

namespace Setup
variable {S : Setup} {σ : Measure S.Γ}

/-- **Odd family of potentials** `a ↦ v_a`, `a ∈ S^{D−1}`. -/
theorem odd_lin (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) : ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 1 ≤ D →
      ∃ Q : sphere (0 : EuclideanSpace ℝ (Fin D)) 1 → S.KK, Continuous Q ∧ (∀ a, Q a ∈ S.KP) ∧
        (∀ a, 2 * (c * (D : ℝ) ^ (-(S.s - t) / 3)) ≤ hsN t (fun x => (Q a).1 x - (Q (-a)).1 x)) ∧
        ∃ ψ : Fin D → (E3 →ᵇ ℂ), (∀ j x, (ψ j x).im = 0) ∧
          ∀ a x, (Q a).1 x = ∑ j, (((a : EuclideanSpace ℝ (Fin D)) j : ℝ) : ℂ) * ψ j x := by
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
  refine ⟨fun a => ⟨_, hq1 a⟩, ?_, hq2, fun a => ?_,
    fun j => ((lm : ℝ) : ℂ) • (φ j).toBoundedContinuousFunction, fun j x => ?_, fun a x => ?_⟩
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
  · show (((lm : ℝ) : ℂ) * φ j x).im = 0
    rw [Complex.im_ofReal_mul, φr, mul_zero]
  · show V a x = _
    rw [hVval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = _ * (((lm : ℝ) : ℂ) * φ j x)
    ring


/-- Two potentials whose data differ by `≤ 2e` give a lower bound for the risk. -/
theorem risk_of_close {t : ℝ} (hts : t ≤ S.s) (ht : 0 ≤ t) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : S.KK → Y} {q1 q2 : S.KK} (h1 : q1 ∈ S.KP) (h2 : q2 ∈ S.KP) {x e : ℝ}
    (hA : ‖A q1 - A q2‖ ≤ 2 * e) (hx : 2 * x ≤ hsN t (fun y => q1.1 y - q2.1 y)) :
    ENNReal.ofReal x ≤ minimaxRisk (emb hts '' S.KP) (Function.extend (emb hts) A 0) e := by
  have hinj := emb_inj (S := S) hts ht
  refine le_trans ?_ (half_invMod_le_risk _ _ _)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  refine le_trans ?_ (le_invMod (mem_image_of_mem _ h1) (mem_image_of_mem _ h2)
    (by rw [hinj.extend_apply, hinj.extend_apply]; exact hA))
  have e2 : ∀ A : ℝ, ENNReal.ofReal A * 2 = ENNReal.ofReal (A * 2) := fun A => by
    rw [ENNReal.ofReal_mul' (by norm_num)]; norm_num
  rw [emb_sub, e2]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Kernel of a linear map: dimension comparison. -/
theorem exists_sphere_ker {D : ℕ} {ι : Type} [Fintype ι] (hD : Fintype.card ι < D)
    (T : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] (ι → ℝ)) :
    ∃ a : sphere (0 : EuclideanSpace ℝ (Fin D)) 1, T a = 0 := by
  obtain ⟨b, hb, hTb⟩ : ∃ b, b ≠ 0 ∧ T b = 0 := by
    by_contra hcon
    push_neg at hcon
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro b hb
      by_contra hne
      exact hcon b hne hb
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_euclideanSpace_fin, Module.finrank_fintype_fun_eq_card] at h1
    omega
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  refine ⟨⟨‖b‖⁻¹ • b, ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hbn.ne']
  · show T (‖b‖⁻¹ • b) = 0
    rw [map_smul, hTb, smul_zero]

/-- **Noise lower bound** (`L_ε^{-(s-t)}`) for any list; the data of `q₁, q₂` differ by `≤ ε` on `Γ²`. -/
theorem born_noise (h0 : (0 : E3) ∈ interior S.K) {n : ℕ} (hn : S.s = n) (hM : 0 < S.M)
    {t : ℝ} (ht : 0 ≤ t) (hts : t < S.s) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) → ∃ q1 q2 : S.KK, q1 ∈ S.KP ∧ q2 ∈ S.KP ∧
      2 * (c * Real.log (1 / ε) ^ (-(S.s - t))) ≤ hsN t (fun y => q1.1 y - q2.1 y) ∧
      ∀ x ∈ S.Γ, ∀ y ∈ S.Γ, ‖S.Wd (q1.1 - q2.1) (embC x) (embC y)‖ ≤ ε := by
  obtain ⟨C0, C, hC0, hC, HR⟩ := S.born_rank
  obtain ⟨c, hc, hfam⟩ := odd_lin h0 hn hM ht hts
  obtain ⟨I, hI, hIb⟩ := S.int_bd
  set a := S.s - t
  have ha : 0 < a := by simp only [a]; linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C3 := (1 + Real.log (C * I + 1)) / Real.log 2
  have hlog0 : 0 ≤ Real.log (C * I + 1) := Real.log_nonneg (by nlinarith [mul_nonneg hC hI])
  have hC3 : 0 ≤ C3 := by positivity
  set K := (C0 + 1) * (C3 + 2) ^ 3
  have hK : 0 < K := by positivity
  refine ⟨c * K ^ (-a / 3), by positivity, fun ε hε hε1 => ?_⟩
  set L := Real.log (1 / ε)
  have hL : 1 ≤ L := by
    simp only [L]; rw [one_div, Real.log_inv, le_neg]
    calc Real.log ε ≤ Real.log (Real.exp (-1)) := Real.log_le_log hε hε1
      _ = -1 := Real.log_exp _
  have hεL : ε = Real.exp (-L) := by simp only [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  set p := ⌈C3 * L⌉₊ + 1
  have hp : 1 ≤ p := by omega
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpL1 : C3 * L ≤ p := by
    have h1 := Nat.le_ceil (C3 * L)
    have e : (p : ℝ) = (⌈C3 * L⌉₊ : ℝ) + 1 := by simp only [p]; push_cast; ring
    rw [e]; linarith
  have hpL2 : (p : ℝ) ≤ (C3 + 2) * L := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg hC3 (by linarith : (0 : ℝ) ≤ L))
    have e : (p : ℝ) = (⌈C3 * L⌉₊ : ℝ) + 1 := by simp only [p]; push_cast; ring
    rw [e]; nlinarith
  obtain ⟨ι, hι, Pp, w, hcard, hadd, hhom, -, happ⟩ := HR p hp
  set D := Fintype.card ι + 1
  have hD1 : 1 ≤ D := by omega
  obtain ⟨Q, -, hQK, hsep, ψ, hψr, hQψ⟩ := hfam D hD1
  -- the linear map `b ↦ Π_p(Σ b_j Re ψ_j)`
  have hint : ∀ b : EuclideanSpace ℝ (Fin D), Integrable (fun x => ∑ j, b j * (ψ j x).re) S.μK := fun b => by
    refine integrable_finsetSum _ fun j _ => (Integrable.const_mul ?_ _)
    obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖(ψ j x).re‖ ≤ B :=
      ⟨‖ψ j‖, fun x => by rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans ((ψ j).norm_coe_le_norm x)⟩
    exact Integrable.of_bound (Complex.continuous_re.comp (ψ j).continuous).aestronglyMeasurable B
      (Eventually.of_forall hB)
  let T : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun b => Pp fun x => ∑ j, b j * (ψ j x).re
      map_add' := fun b b' => by
        rw [← hadd _ _ (hint b) (hint b')]
        congr 1; funext x
        simp only [Pi.add_apply, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r b => by
        rw [RingHom.id_apply, ← hhom]
        congr 1; funext x
        simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  obtain ⟨a0, ha0⟩ := exists_sphere_ker (by omega : Fintype.card ι < D) T
  set q1 := Q a0
  set q2 := Q (-a0)
  -- `Re(q₁ − q₂) = 2 Σ a_j Re ψ_j`, and `Π_p` vanishes
  have hdiff : (fun x => (q1.1 x - q2.1 x).re) =
      (2 : ℝ) • fun x => ∑ j, ((a0 : EuclideanSpace ℝ (Fin D)) j) * (ψ j x).re := by
    funext x
    show ((Q a0).1 x - (Q (-a0)).1 x).re = 2 * ∑ j, ((a0 : EuclideanSpace ℝ (Fin D)) j) * (ψ j x).re
    rw [hQψ a0 x, hQψ (-a0) x, Complex.sub_re, Complex.re_sum, Complex.re_sum]
    simp only [Complex.re_ofReal_mul]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (((-a0 : sphere (0 : EuclideanSpace ℝ (Fin D)) 1) : EuclideanSpace ℝ (Fin D)) j) =
        -((a0 : EuclideanSpace ℝ (Fin D)) j) := rfl
    rw [e]; ring
  have hP0 : Pp (fun x => (q1.1 x - q2.1 x).re) = 0 := by
    rw [hdiff, hhom]
    have : T a0 = 0 := ha0
    show (2 : ℝ) • T a0 = 0
    rw [this, smul_zero]
  obtain ⟨hvi, hvI⟩ := hIb q1 q2
  refine ⟨q1, q2, hQK a0, hQK (-a0), ?_, fun x hx y hy => ?_⟩
  · -- separation
    refine le_trans ?_ (hsep a0)
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have hDr : (D : ℝ) ≤ K * L ^ 3 := by
      have h1 : (D : ℝ) ≤ (C0 + 1) * (p : ℝ) ^ 3 := by
        have e : (D : ℝ) = (Fintype.card ι : ℝ) + 1 := by simp only [D]; push_cast; ring
        have : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ hpr
        rw [e]; nlinarith
      have h2 : (p : ℝ) ^ 3 ≤ ((C3 + 2) * L) ^ 3 := pow_le_pow_left₀ (by linarith) hpL2 3
      calc (D : ℝ) ≤ (C0 + 1) * (p : ℝ) ^ 3 := h1
        _ ≤ (C0 + 1) * ((C3 + 2) * L) ^ 3 := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = K * L ^ 3 := by show _ = (C0 + 1) * (C3 + 2) ^ 3 * L ^ 3; ring
    have hD0 : (0 : ℝ) < D := by positivity
    have h3 : (K * L ^ 3) ^ (-a / 3) ≤ (D : ℝ) ^ (-a / 3) :=
      Real.rpow_le_rpow_of_nonpos hD0 hDr (by linarith)
    have h4 : (K * L ^ 3) ^ (-a / 3) = K ^ (-a / 3) * L ^ (-a) := by
      rw [Real.mul_rpow hK.le (pow_nonneg (by linarith) 3), ← Real.rpow_natCast L 3,
        ← Real.rpow_mul (by linarith), show ((3 : ℕ) : ℝ) * (-a / 3) = -a by push_cast; ring]
    rw [← h4]; exact h3
  · -- difference of the data
    have h1 := happ _ hvi x hx y hy
    rw [hP0] at h1
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, sub_zero] at h1
    rw [S.Wd_bW q1 q2 hx hy] at h1
    refine h1.trans ?_
    have hCI : 0 < C * I + 1 := by nlinarith [mul_nonneg hC hI]
    have h2 : (1 / 2 : ℝ) ^ p * (C * I + 1) ≤ ε := by
      have e : (1 / 2 : ℝ) ^ p = Real.exp (-(p * Real.log 2)) := by
        rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast, one_div,
          inv_pow]
      rw [e, hεL]
      conv_lhs => rw [← Real.exp_log hCI]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h3 : C3 * Real.log 2 = 1 + Real.log (C * I + 1) := div_mul_cancel₀ _ hl2.ne'
      have h4 : C3 * L * Real.log 2 ≤ p * Real.log 2 := mul_le_mul_of_nonneg_right hpL1 hl2.le
      have h5 : C3 * L * Real.log 2 = L * (1 + Real.log (C * I + 1)) := by
        rw [mul_right_comm, h3]; ring
      nlinarith [mul_nonneg hlog0 (by linarith : (0 : ℝ) ≤ L - 1)]
    have h6 : 0 ≤ (1 / 2 : ℝ) ^ p := by positivity
    calc C * (1 / 2) ^ p * ∫ z, |(q1.1 z - q2.1 z).re| ∂S.μK ≤ C * (1 / 2) ^ p * I :=
          mul_le_mul_of_nonneg_left hvI (by positivity)
      _ ≤ (1 / 2) ^ p * (C * I + 1) := by nlinarith
      _ ≤ ε := h2

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.odd_lin
#print axioms PaperVerify.IM8.Setup.born_noise
