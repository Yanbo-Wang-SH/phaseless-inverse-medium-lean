import PaperVerify.IM8StB

/-!
# steerlem, Step 4: expansion of the density

* `fld_meas`: the pointwise fields are measurable; `gz_bd`, `Ut_bd`, `yt_bd`, `rho_bd`: polynomial bounds in the
  ball (away from the origin);
* **`dens_expand`**: `T(z)NT(z)ᵗ = T₀NT₀ᵗ(z) + ∫u(w)[Re Φ·𝒫(z,w) + H(z,w)]dw + error`, `𝒫(z,w) = 2T₀(z)NT₀(w)ᵗ`,
  error `≤ m²(2M·W(Q_uE + Q_vM) + (W(Q_u+Q_v)M)²)`.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8

theorem dens_expand {ι : Type*} [Fintype ι] {μ : Measure E3} [IsFiniteMeasure μ] {N : ι → ι → ℝ} (hNs : ∀ i j, N i j = N j i) (hN1 : ∀ i j, |N i j| ≤ 1)
    {m M E Mρ Qu Qv Ck V : ℝ} (hm : (Fintype.card ι : ℝ) ≤ m) (hV : μ.real univ ≤ V)
    {φ φ0 ρ : ι → E3 → ℂ} {k : E3 → ℂ} {u v : E3 → ℝ} {a a0 : ι → ℂ}
    (hk : Integrable k μ) (hk1 : ∫ w, ‖k w‖ ∂μ ≤ Ck) (hkr : ∀ w, (k w).im = 0)
    (mφ : ∀ i, AEStronglyMeasurable (φ i) μ) (mφ0 : ∀ i, AEStronglyMeasurable (φ0 i) μ) (mρ : ∀ i, AEStronglyMeasurable (ρ i) μ)
    (mu : Measurable u) (mv : Measurable v)
    (h : ∀ i, a i - a0 i = ∫ w, (k w + ρ i w) * (((u w + v w : ℝ) : ℂ) * φ i w) ∂μ)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hMρ : 0 ≤ Mρ) (hQu : 0 ≤ Qu) (hQv : 0 ≤ Qv)
    (b1 : ∀ i, ∀ᵐ w ∂μ, ‖φ i w‖ ≤ M) (b2 : ∀ i, ∀ᵐ w ∂μ, ‖φ0 i w‖ ≤ M) (b3 : ∀ i, ∀ᵐ w ∂μ, ‖φ i w - φ0 i w‖ ≤ E)
    (b4 : ∀ i, ∀ᵐ w ∂μ, ‖ρ i w‖ ≤ Mρ) (bu : ∀ w, |u w| ≤ Qu) (bv : ∀ w, |v w| ≤ Qv) (ba0 : ∀ i, ‖a0 i‖ ≤ M) :
    |∑ i, ∑ j, (a i).re * N i j * (a j).re - (∑ i, ∑ j, (a0 i).re * N i j * (a0 j).re +
        ∫ w, u w * ((k w).re * (2 * ∑ i, ∑ j, (a0 i).re * N i j * (φ0 j w).re) + 2 * ∑ i, ∑ j, (a0 i).re * N i j * (ρ j w * φ0 j w).re) ∂μ)| ≤
      m ^ 2 * (2 * M * ((Ck + Mρ * V) * (Qu * E + Qv * M)) + ((Ck + Mρ * V) * ((Qu + Qv) * M)) ^ 2) := by
  obtain ⟨W, hW⟩ : ∃ W, W = Ck + Mρ * V := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := measureReal_nonneg.trans hV
  have hCk0 : 0 ≤ Ck := (integral_nonneg fun w => norm_nonneg _).trans hk1
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  rw [← hW]
  -- general estimate
  have gen : ∀ (i : ι) (f : E3 → ℂ) (T : ℝ), 0 ≤ T → AEStronglyMeasurable f μ → (∀ᵐ w ∂μ, ‖f w‖ ≤ T) →
      Integrable (fun w => (k w + ρ i w) * f w) μ ∧ ‖∫ w, (k w + ρ i w) * f w ∂μ‖ ≤ W * T := by
    intro i f T hT mf hf
    have hρi : Integrable (ρ i) μ := Integrable.of_bound (mρ i) Mρ (b4 i)
    have hsum : Integrable (fun w => (‖k w‖ + Mρ) * T) μ := (hk.norm.add (integrable_const _)).mul_const T
    have hle : ∀ᵐ w ∂μ, ‖(k w + ρ i w) * f w‖ ≤ (‖k w‖ + Mρ) * T := by
      filter_upwards [hf, b4 i] with w h1 h2
      rw [norm_mul]
      exact mul_le_mul ((norm_add_le _ _).trans (by linarith)) h1 (norm_nonneg _) (by positivity)
    have hI : Integrable (fun w => (k w + ρ i w) * f w) μ := hsum.mono' ((hk.aestronglyMeasurable.add (mρ i)).mul mf) hle
    refine ⟨hI, (norm_integral_le_of_norm_le hsum hle).trans ?_⟩
    rw [integral_mul_const, integral_add hk.norm (integrable_const _), integral_const, smul_eq_mul, hW]
    have : μ.real univ * Mρ ≤ V * Mρ := by gcongr
    have : ∫ w, ‖k w‖ ∂μ + μ.real univ * Mρ ≤ Ck + Mρ * V := by linarith
    gcongr
  have muC : Measurable fun w => ((u w : ℝ) : ℂ) := Complex.measurable_ofReal.comp mu
  have mvC : Measurable fun w => ((v w : ℝ) : ℂ) := Complex.measurable_ofReal.comp mv
  obtain ⟨d1, hd1⟩ : ∃ d1 : ι → ℂ, ∀ i, d1 i = ∫ w, (k w + ρ i w) * ((u w : ℂ) * φ0 i w) ∂μ := ⟨_, fun _ => rfl⟩
  have i1 : ∀ i, Integrable (fun w => (k w + ρ i w) * ((u w : ℂ) * φ0 i w)) μ := fun i =>
    (gen i _ (Qu * M) (by positivity) (muC.aestronglyMeasurable.mul (mφ0 i)) (by
      filter_upwards [b2 i] with w h1
      rw [Pi.mul_apply, norm_mul, Complex.norm_real]; exact mul_le_mul (bu w) h1 (norm_nonneg _) hQu)).1
  have e2 := fun i => gen i (fun w => ((u w + v w : ℝ) : ℂ) * φ i w) ((Qu + Qv) * M) (by positivity)
    (((muC.add mvC).aestronglyMeasurable.congr (Filter.Eventually.of_forall fun w => by simp)).mul (mφ i)) (by
      filter_upwards [b1 i] with w h1
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add (bu w) (bv w))) h1 (norm_nonneg _) (by positivity))
  have hδ : ∀ i, ‖a i - a0 i‖ ≤ W * ((Qu + Qv) * M) := fun i => by rw [h i]; exact (e2 i).2
  have hδ1 : ∀ i, ‖(a i - a0 i) - d1 i‖ ≤ W * (Qu * E + Qv * M) := by
    intro i
    have e3 := gen i (fun w => (u w : ℂ) * (φ i w - φ0 i w) + (v w : ℂ) * φ i w) (Qu * E + Qv * M) (by positivity)
      ((muC.aestronglyMeasurable.mul ((mφ i).sub (mφ0 i))).add (mvC.aestronglyMeasurable.mul (mφ i))) (by
        filter_upwards [b1 i, b3 i] with w h1 h3
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real]; exact mul_le_mul (bu w) h3 (norm_nonneg _) hQu
        · rw [norm_mul, Complex.norm_real]; exact mul_le_mul (bv w) h1 (norm_nonneg _) hQv)
    rw [h i, hd1, ← integral_sub (e2 i).1 (i1 i)]
    refine le_trans (le_of_eq ?_) e3.2
    congr 2; funext w; push_cast; ring
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ j, c j = ∑ i, (a0 i).re * N i j := ⟨_, fun _ => rfl⟩
  have hdbl : ∀ x : ι → ℝ, ∑ i, ∑ j, (a0 i).re * N i j * x j = ∑ j, c j * x j := fun x => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [hc, Finset.sum_mul]
  have hint : ∫ w, u w * ((k w).re * (2 * ∑ i, ∑ j, (a0 i).re * N i j * (φ0 j w).re) + 2 * ∑ i, ∑ j, (a0 i).re * N i j * (ρ j w * φ0 j w).re) ∂μ =
      2 * ∑ i, ∑ j, (a0 i).re * N i j * (d1 j).re := by
    have i2 : ∀ j, Integrable (fun w => 2 * c j * ((k w + ρ j w) * ((u w : ℂ) * φ0 j w)).re) μ := fun j => (i1 j).re.const_mul _
    have e4 : ∀ j, (d1 j).re = ∫ w, ((k w + ρ j w) * ((u w : ℂ) * φ0 j w)).re ∂μ := fun j => by
      rw [hd1]; exact (Complex.reCLM.integral_comp_comm (i1 j)).symm
    rw [hdbl fun j => (d1 j).re, Finset.mul_sum]
    have e5 : ∀ j, 2 * (c j * (d1 j).re) = ∫ w, 2 * c j * ((k w + ρ j w) * ((u w : ℂ) * φ0 j w)).re ∂μ := fun j => by
      rw [e4, integral_const_mul]; ring
    simp_rw [e5]
    rw [← integral_finsetSum _ fun j _ => i2 j]
    congr 1; funext w
    rw [hdbl fun j => (φ0 j w).re, hdbl fun j => (ρ j w * φ0 j w).re, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 := hkr w
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, h0]
    ring
  rw [hint]
  obtain ⟨η1, hη1⟩ : ∃ η1, η1 = W * (Qu * E + Qv * M) := ⟨_, rfl⟩
  obtain ⟨η2, hη2⟩ : ∃ η2, η2 = W * ((Qu + Qv) * M) := ⟨_, rfl⟩
  rw [← hη1] at hδ1 ⊢
  rw [← hη2] at hδ ⊢
  have hη10 : 0 ≤ η1 := by rw [hη1]; positivity
  have hη20 : 0 ≤ η2 := by rw [hη2]; positivity
  have hsw : ∑ i, ∑ j, ((a i).re - (a0 i).re) * N i j * (a0 j).re = ∑ i, ∑ j, (a0 i).re * N i j * ((a j).re - (a0 j).re) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hNs j i]; ring
  have e6 : ∑ i, ∑ j, (a i).re * N i j * (a j).re - (∑ i, ∑ j, (a0 i).re * N i j * (a0 j).re + 2 * ∑ i, ∑ j, (a0 i).re * N i j * (d1 j).re) =
      ∑ i, ∑ j, (2 * ((a0 i).re * N i j * (((a j).re - (a0 j).re) - (d1 j).re)) + ((a i).re - (a0 i).re) * N i j * ((a j).re - (a0 j).re)) := by
    have e7 : ∑ i, ∑ j, (2 * ((a0 i).re * N i j * (((a j).re - (a0 j).re) - (d1 j).re)) + ((a i).re - (a0 i).re) * N i j * ((a j).re - (a0 j).re)) =
        ∑ i, ∑ j, (a i).re * N i j * (a j).re - ∑ i, ∑ j, (a0 i).re * N i j * (a0 j).re - 2 * ∑ i, ∑ j, (a0 i).re * N i j * (d1 j).re +
          (∑ i, ∑ j, (a0 i).re * N i j * ((a j).re - (a0 j).re) - ∑ i, ∑ j, ((a i).re - (a0 i).re) * N i j * (a0 j).re) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e7, hsw]; ring
  rw [e6]
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  have hterm : ∀ i j, |2 * ((a0 i).re * N i j * (((a j).re - (a0 j).re) - (d1 j).re)) + ((a i).re - (a0 i).re) * N i j * ((a j).re - (a0 j).re)| ≤
      2 * M * η1 + η2 ^ 2 := by
    intro i j
    have t1 : |(a0 i).re| ≤ M := (Complex.abs_re_le_norm _).trans (ba0 i)
    have t2 : |((a j).re - (a0 j).re) - (d1 j).re| ≤ η1 := by
      have := (Complex.abs_re_le_norm ((a j - a0 j) - d1 j)).trans (hδ1 j)
      simpa using this
    have t3 : ∀ i, |(a i).re - (a0 i).re| ≤ η2 := fun i => by
      have := (Complex.abs_re_le_norm (a i - a0 i)).trans (hδ i)
      simpa using this
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := hN1 i j
      calc _ ≤ 2 * (M * 1 * η1) := by gcongr
        _ = _ := by ring
    · rw [abs_mul, abs_mul]
      have := hN1 i j; have t4 := t3 i; have t5 := t3 j
      calc _ ≤ η2 * 1 * η2 := by gcongr
        _ = _ := by ring
  have hT0 : 0 ≤ 2 * M * η1 + η2 ^ 2 := by positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : ι, ∑ _j : ι, (2 * M * η1 + η2 ^ 2) := Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (2 * M * η1 + η2 ^ 2)) := by simp <;> ring
    _ ≤ m * (m * (2 * M * η1 + η2 ^ 2)) := by gcongr
    _ = _ := by ring

namespace FM
variable (F : FM) (n : ℕ)

theorem hx_meas (k D : ℝ) (a : WI n) : Measurable (hx k D a) := (wav_meas k a.1 (ph_cont _ _)).const_mul _

theorem Vpair_meas (k R : ℝ) (g : XR R) : StronglyMeasurable fun z => pair (muR R) (Vz k R z) g := by
  have h := Vf_stronglyMeasurable (muR R) (Kre_meas k) (Lp.stronglyMeasurable g)
  have e : (fun z => pair (muR R) (Vz k R z) g) = Vfun (muR R) (Kre k) g := by
    funext z
    rw [Vfun, pair_apply]
    refine integral_congr_ae ?_
    filter_upwards [Vz_ae k R z] with w hw
    rw [hw]
  rw [e]; exact h

theorem fld_meas (ω s : WI n → ℂ) (g : XR F.R) : StronglyMeasurable (F.fld n ω s g) := by
  have e : F.fld n ω s g = fun z => ∑ a, F.cf n ω s g a * (hx F.k F.R a z : ℂ) + pair (muR F.R) (Vz F.k F.R z) g := funext fun z => F.fld_cf n ω s g z
  rw [e]
  have h1 : Measurable fun z => ∑ a, F.cf n ω s g a * (hx F.k F.R a z : ℂ) :=
    Finset.measurable_sum _ fun a _ => (Complex.measurable_ofReal.comp (hx_meas n F.k F.R a)).const_mul _
  exact h1.stronglyMeasurable.add (Vpair_meas F.k F.R g)

/-- `ρ_ω(z,w)` as a function of `w` is the field of a source supported in `B_b`. -/
theorem rho_fld (ω : WI n → ℂ) (T : XR F.R →L[ℂ] XR F.R) (z w : E3) :
    F.rho n ω T z w = F.fld n ω (fun a => ω a * (hx F.k F.R a z : ℂ)) (T (F.gz n ω z)) w := by
  rw [rho, fld, pair_symm]

theorem rho_symm (ω : WI n → ℂ) {T : XR F.R →L[ℂ] XR F.R} (hT : ∀ f g, pair (muR F.R) (T f) g = pair (muR F.R) f (T g)) (z w : E3) :
    F.rho n ω T z w = F.rho n ω T w z := by
  rw [rho, rho, hT, pair_symm]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Constant in the polynomial bounds. -/
theorem poly_bds : ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ z : E3, z ≠ 0 → ‖z‖ ≤ F.R → (∀ a : WI n, |hx F.k F.R a z| ≤ C * (n : ℝ) ^ 2) ∧
    ∀ ω : WI n → ℂ, (∀ a, ‖ω a‖ ≤ F.CW) → ‖F.gz n ω z‖ ≤ C * (n : ℝ) ^ 6 := by
  obtain ⟨CV, hCV0, hCV⟩ := Vz_norm F.k F.R
  have hc : 0 ≤ cRR F.R := Real.sqrt_nonneg _
  have hCW := F.CW_nonneg
  refine ⟨1 + 4 * cRR F.R + CV + 64 * F.CW * cRR F.R, by have : 0 ≤ F.CW * cRR F.R := by positivity
                                                         linarith, fun n hn z hz hzR => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ∀ a : WI n, |hx F.k F.R a z| ≤ 4 * cRR F.R * (n : ℝ) ^ 2 := fun a =>
    (hx_sup F.hk F.hR F.hkR a hz hzR).trans (by
      calc cRR F.R * ((n : ℝ) + 1) ^ 2 ≤ cRR F.R * (2 * (n : ℝ)) ^ 2 := by gcongr; linarith
        _ = _ := by ring)
  refine ⟨fun a => (h1 a).trans ?_, fun ω hω => ?_⟩
  · gcongr; have : 0 ≤ F.CW * cRR F.R := by positivity
    linarith
  · have hcard : (Fintype.card (WI n) : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by
      have : (Fintype.card (WI n) : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by exact_mod_cast WI_card n
      calc _ ≤ ((n : ℝ) + 1) ^ 4 := this
        _ ≤ (2 * (n : ℝ)) ^ 4 := by gcongr; linarith
        _ = _ := by ring
    have h2 : ‖∑ a, (ω a * (hx F.k F.R a z : ℂ)) • F.h n a‖ ≤ 16 * (n : ℝ) ^ 4 * (F.CW * (4 * cRR F.R * (n : ℝ) ^ 2)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (F.CW * (4 * cRR F.R * (n : ℝ) ^ 2)) fun a _ => ?_).trans ?_)
      · rw [norm_smul, show ‖F.h n a‖ = 1 from (F.h_on n).1 a, mul_one, norm_mul, Complex.norm_real]
        exact mul_le_mul (hω a) (h1 a) (norm_nonneg _) hCW
      · rw [nsmul_eq_mul, Finset.card_univ]; gcongr
    have h6 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn1
    rw [gz]
    refine (norm_add_le _ _).trans ((add_le_add (hCV z) h2).trans ?_)
    have e : 16 * (n : ℝ) ^ 4 * (F.CW * (4 * cRR F.R * (n : ℝ) ^ 2)) = 64 * F.CW * cRR F.R * (n : ℝ) ^ 6 := by ring
    rw [e]
    have h7 : CV ≤ CV * (n : ℝ) ^ 6 := le_mul_of_one_le_right hCV0 h6
    have h8 : 0 ≤ (1 + 4 * cRR F.R) * (n : ℝ) ^ 6 := by positivity
    have e2 : (1 + 4 * cRR F.R + CV + 64 * F.CW * cRR F.R) * (n : ℝ) ^ 6 = (1 + 4 * cRR F.R) * (n : ℝ) ^ 6 + CV * (n : ℝ) ^ 6 + 64 * F.CW * cRR F.R * (n : ℝ) ^ 6 := by ring
    rw [e2]; linarith

/-- Supremum of the fields. -/
theorem fld_bd {C : ℝ} {n : ℕ} (hC : 1 ≤ C) (hn : 1 ≤ n) {z : E3} (h1 : ∀ a : WI n, |hx F.k F.R a z| ≤ C * (n : ℝ) ^ 2) {ω s : WI n → ℂ}
    (h2 : ‖F.gz n ω z‖ ≤ C * (n : ℝ) ^ 6) {S0 G0 : ℝ} (hS : ∑ a, ‖s a‖ ≤ S0) {g : XR F.R} (hg : ‖g‖ ≤ G0) :
    ‖F.fld n ω s g z‖ ≤ (S0 + G0) * (C * (n : ℝ) ^ 6) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h26 : C * (n : ℝ) ^ 2 ≤ C * (n : ℝ) ^ 6 := by gcongr <;> first | exact hn1 | norm_num
  have hS0 : 0 ≤ S0 := (Finset.sum_nonneg fun a _ => norm_nonneg _).trans hS
  have hG0 : 0 ≤ G0 := (norm_nonneg _).trans hg
  rw [fld, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc _ ≤ ∑ a, ‖s a‖ * (C * (n : ℝ) ^ 6) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => by
          rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_left ((h1 a).trans h26) (norm_nonneg _))
      _ = (∑ a, ‖s a‖) * (C * (n : ℝ) ^ 6) := by rw [Finset.sum_mul]
      _ ≤ _ := by gcongr
  · calc _ ≤ ‖F.gz n ω z‖ * ‖g‖ := pair_le _ _ _
      _ ≤ (C * (n : ℝ) ^ 6) * G0 := by gcongr
      _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.dens_expand
#print axioms PaperVerify.IM8.FM.poly_bds
#print axioms PaperVerify.IM8.FM.fld_bd
