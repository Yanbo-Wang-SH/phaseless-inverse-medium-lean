import PaperVerify.IM8StKer
import PaperVerify.IM8KernelEta
import PaperVerify.IM8Scattered

/-!
# steerlem, preparation 2: holomorphic extension of the fields on the outer annulus

Annulus `Sc R = {R/2 ≤ |x| ≤ R}`.
* `VcC k b R ζ ∈ L²(B_R)`: the holomorphic extension of `w ↦ 1_{B_b}(w) Re Φ(ζ-w)`; `VcC_hol`: it is holomorphic
  and bounded on `Eeta (Sc R) δ`, and at real points its pairing with `g` supported in `B_b` agrees with that of `Vz`;
* `HExt S δ β M f F`: `F` is a holomorphic extension of `f` to the complex `δ`-neighborhood of `S`, with
  `|F| ≤ Me^{βd′}` (at distance `< d′ ≤ δ`); sums, products, real parts;
* `hcC_hext`: regular waves; **`fld_hext`**: fields given by sources supported in `B_b`.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8

def Sc (R : ℝ) : Set E3 := {x | R / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R}

theorem Kre_half (k : ℝ) (x w : E3) : Kre k (x, w) = 1 / 2 * (Phic k (embC w) (embC x) + Phic (-k) (embC w) (embC x)) := by
  rw [Phic_embC, Phic_embC, PhiK_symm k w x, PhiK_symm (-k) w x]
  have h : PhiK (-k) (x, w) = (starRingEnd ℂ) (PhiK k (x, w)) := by
    simp only [PhiK]
    rw [map_div₀, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  rw [h, Complex.add_conj, Kre]; push_cast; ring

noncomputable def VcC (k b R : ℝ) (ζ : Fin 3 → ℂ) : XR R :=
  (1 / 2 : ℂ) • (L2lift (muR R) (PhiD k (ball 0 b)) ζ + L2lift (muR R) (PhiD (-k) (ball 0 b)) ζ)

theorem PhiD_lift (k : ℝ) {D : Set E3} (hDm : MeasurableSet D) (R : ℝ) {U : Set (Fin 3 → ℂ)} (hU : IsOpen U) {c0 Mw : ℝ} (hc0 : 0 < c0)
    (hre : ∀ y ∈ U, ∀ x ∈ D, c0 ≤ (csq (embC x) y).re) (hMw : ∀ y ∈ U, ∀ x ∈ D, ‖csq (embC x) y‖ ≤ Mw) :
    DifferentiableOn ℂ (L2lift (muR R) (PhiD k D)) U ∧ (∃ C, ∀ y ∈ U, ‖L2lift (muR R) (PhiD k D) y‖ ≤ C) ∧
      ∀ y ∈ U, (L2lift (muR R) (PhiD k D) y : E3 → ℂ) =ᵐ[muR R] PhiD k D y := by
  set B : ℝ := Real.exp (|k| * Mw ^ (1 / 2 : ℝ)) / (4 * Real.pi * c0 ^ (1 / 2 : ℝ))
  have hB0 : 0 ≤ B := by have := Real.pi_pos; positivity
  have hmeas : ∀ y, StronglyMeasurable (PhiD k D y) := fun y =>
    ((Phic_measurable k y).indicator hDm).stronglyMeasurable
  have hM : ∀ y ∈ U, ∀ x, ‖PhiD k D y x‖ ≤ B := by
    intro y hy x
    by_cases hx : x ∈ D
    · simp only [PhiD, indicator_of_mem hx]
      exact norm_Phic_le k hc0 (hre y hy x hx) (hMw y hy x hx)
    · simp only [PhiD, indicator_of_notMem hx, norm_zero]; exact hB0
  have hd : ∀ x, DifferentiableOn ℂ (fun y => PhiD k D y x) U := by
    intro x
    by_cases hx : x ∈ D
    · simp only [PhiD, indicator_of_mem hx]
      intro y hy
      have hpos : 0 < (csq y (embC x)).re := by
        rw [csq_symm]; exact hc0.trans_le (hre y hy x hx)
      have := differentiableAt_Phic k (z := embC x) hpos
      simp_rw [Phic_symm k (embC x)]
      exact this.differentiableWithinAt
    · simp only [PhiD, indicator_of_notMem hx]
      exact differentiableOn_const 0
  refine ⟨L2lift_differentiableOn hU hmeas hd hB0 hM, ⟨_, fun y hy => L2lift_norm_le hmeas hB0 hM hy⟩, fun y hy => ?_⟩
  have hm := memLp_of_U (μ := muR R) hmeas hM hy
  rw [L2lift_eq hm]; exact MemLp.coeFn_toLp hm

/-- `g` is supported in `B_b`. -/
def SupB (b R : ℝ) (g : XR R) : Prop := ∀ᵐ w ∂(muR R), w ∉ ball (0 : E3) b → (g : E3 → ℂ) w = 0

theorem embC_mem {S : Set E3} {δ : ℝ} (hδ : 0 < δ) {x : E3} (hx : x ∈ S) : embC x ∈ Eeta S δ := by
  simp only [Eeta, mem_iUnion]; exact ⟨x, hx, mem_ball_self hδ⟩

theorem VcC_hol (k : ℝ) {b R : ℝ} (hR : 0 < R) (hbR : b ≤ R / 100) : ∃ δ C : ℝ, 0 < δ ∧ δ ≤ R / 200 ∧ 0 ≤ C ∧
    DifferentiableOn ℂ (VcC k b R) (Eeta (Sc R) δ) ∧ (∀ ζ ∈ Eeta (Sc R) δ, ‖VcC k b R ζ‖ ≤ C) ∧
    ∀ x ∈ Sc R, ∀ g, SupB b R g → pair (muR R) (VcC k b R (embC x)) g = pair (muR R) (Vz k R x) g := by
  obtain ⟨η, hη, hsm⟩ := exists_eta (d0 := R / 4) (CD := 2 * R) (by positivity) (by positivity)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min η (R / 200) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδη : δ ≤ η := by rw [hδ]; exact min_le_left _ _
  have hsm' : 4 * (2 * R) * δ + 4 * δ ^ 2 ≤ (R / 4) ^ 2 / 2 := le_trans (by gcongr) hsm
  have hb := csq_bounds_eta (Er := Sc R) (D := ball (0 : E3) b) (d0 := R / 4) (CD := 2 * R) (by positivity) hδ0 (by
    intro e he x hx
    rw [mem_ball_zero_iff] at hx
    have h1 := norm_sub_norm_le e x
    have h2 := norm_sub_le e x
    exact ⟨by linarith [he.1], by linarith [he.2]⟩) hsm'
  have hc : (0 : ℝ) < (R / 4) ^ 2 / 2 := by positivity
  obtain ⟨a1, ⟨C1, a2⟩, a3⟩ := PhiD_lift k (measurableSet_ball (x := (0 : E3)) (ε := b)) R (Eeta_open (Sc R) δ) hc
    (fun y hy x hx => (hb y hy x hx).1) (fun y hy x hx => (hb y hy x hx).2)
  obtain ⟨b1, ⟨C2, b2⟩, b3⟩ := PhiD_lift (-k) (measurableSet_ball (x := (0 : E3)) (ε := b)) R (Eeta_open (Sc R) δ) hc
    (fun y hy x hx => (hb y hy x hx).1) (fun y hy x hx => (hb y hy x hx).2)
  refine ⟨δ, |C1| + |C2|, hδ0, by rw [hδ]; exact min_le_right _ _, by positivity, (by unfold VcC; exact (a1.add b1).const_smul (1 / 2 : ℂ)), fun ζ hζ => ?_, fun x hx g hg => ?_⟩
  · rw [VcC, norm_smul]
    have h1 := (norm_add_le (L2lift (muR R) (PhiD k (ball 0 b)) ζ) (L2lift (muR R) (PhiD (-k) (ball 0 b)) ζ))
    have h2 := (a2 ζ hζ).trans (le_abs_self _)
    have h3 := (b2 ζ hζ).trans (le_abs_self _)
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h4]; linarith [abs_nonneg C1, abs_nonneg C2]
  · have hm := embC_mem hδ0 hx
    rw [pair_apply, pair_apply]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (L2lift (muR R) (PhiD k (ball 0 b)) (embC x) + L2lift (muR R) (PhiD (-k) (ball 0 b)) (embC x)),
      Lp.coeFn_add (L2lift (muR R) (PhiD k (ball 0 b)) (embC x)) (L2lift (muR R) (PhiD (-k) (ball 0 b)) (embC x)),
      a3 _ hm, b3 _ hm, Vz_ae k R x, hg] with w e1 e2 e3 e4 e5 e6
    have e7 : (VcC k b R (embC x) : E3 → ℂ) w = 1 / 2 * (PhiD k (ball 0 b) (embC x) w + PhiD (-k) (ball 0 b) (embC x) w) := by
      refine e1.trans ?_
      rw [Pi.smul_apply, e2, Pi.add_apply, e3, e4, smul_eq_mul]
    rw [e7, e5]
    by_cases hw : w ∈ ball (0 : E3) b
    · simp only [PhiD, indicator_of_mem hw]
      rw [Kre_half]
    · rw [e6 hw, mul_zero, mul_zero]

/-! ## Holomorphic extension -/

structure HExt (S : Set E3) (δ β M : ℝ) (f : E3 → ℂ) (F : (Fin 3 → ℂ) → ℂ) : Prop where
  re : ∀ x ∈ S, F (embC x) = f x
  df : DifferentiableOn ℂ F (Eeta S δ)
  bd : ∀ d' ≤ δ, ∀ x ∈ S, ∀ ζ, ‖ζ - embC x‖ < d' → ‖F ζ‖ ≤ M * Real.exp (β * d')

namespace HExt
variable {S : Set E3} {δ β M : ℝ} {f : E3 → ℂ} {F : (Fin 3 → ℂ) → ℂ}

theorem mono (h : HExt S δ β M f F) {β' M' : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ M') (hβ : β ≤ β') : HExt S δ β' M' f F := by
  refine ⟨h.re, h.df, fun d' hd x hx ζ hζ => (h.bd d' hd x hx ζ hζ).trans ?_⟩
  have : 0 ≤ d' := (norm_nonneg _).trans hζ.le
  have hM0' : 0 ≤ M' := hM0.trans hM
  gcongr

theorem congr (h : HExt S δ β M f F) {g : E3 → ℂ} (hg : ∀ x ∈ S, g x = f x) : HExt S δ β M g F :=
  ⟨fun x hx => by rw [h.re x hx, hg x hx], h.df, h.bd⟩

theorem add {M' : ℝ} {g : E3 → ℂ} {G : (Fin 3 → ℂ) → ℂ} (h : HExt S δ β M f F) (h' : HExt S δ β M' g G) :
    HExt S δ β (M + M') (fun x => f x + g x) fun ζ => F ζ + G ζ :=
  ⟨fun x hx => by rw [h.re x hx, h'.re x hx], h.df.add h'.df, fun d' hd x hx ζ hζ => by
    rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add (h.bd d' hd x hx ζ hζ) (h'.bd d' hd x hx ζ hζ))⟩

theorem const_mul (h : HExt S δ β M f F) (c : ℂ) : HExt S δ β (‖c‖ * M) (fun x => c * f x) fun ζ => c * F ζ :=
  ⟨fun x hx => by rw [h.re x hx], h.df.const_mul c, fun d' hd x hx ζ hζ => by
    rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.bd d' hd x hx ζ hζ) (norm_nonneg _)⟩

theorem sum {ι : Type*} (s : Finset ι) {M : ι → ℝ} {f : ι → E3 → ℂ} {F : ι → (Fin 3 → ℂ) → ℂ} (h : ∀ i ∈ s, HExt S δ β (M i) (f i) (F i)) :
    HExt S δ β (∑ i ∈ s, M i) (fun x => ∑ i ∈ s, f i x) fun ζ => ∑ i ∈ s, F i ζ :=
  ⟨fun x hx => Finset.sum_congr rfl fun i hi => (h i hi).re x hx, DifferentiableOn.fun_sum fun i hi => (h i hi).df, fun d' hd x hx ζ hζ => by
    rw [Finset.sum_mul]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi).bd d' hd x hx ζ hζ)⟩

theorem mul {M' β' : ℝ} {g : E3 → ℂ} {G : (Fin 3 → ℂ) → ℂ} (h : HExt S δ β M f F) (h' : HExt S δ β' M' g G) (hM : 0 ≤ M) :
    HExt S δ (β + β') (M * M') (fun x => f x * g x) fun ζ => F ζ * G ζ :=
  ⟨fun x hx => by rw [h.re x hx, h'.re x hx], h.df.mul h'.df, fun d' hd x hx ζ hζ => by
    have e : M * M' * Real.exp ((β + β') * d') = (M * Real.exp (β * d')) * (M' * Real.exp (β' * d')) := by
      rw [add_mul, Real.exp_add]; ring
    rw [norm_mul, e]
    exact mul_le_mul (h.bd d' hd x hx ζ hζ) (h'.bd d' hd x hx ζ hζ) (norm_nonneg _) (by positivity)⟩

/-- Coordinatewise conjugation. -/
def cj3 (ζ : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => (starRingEnd ℂ) (ζ i)

theorem cj3_sub (ζ : Fin 3 → ℂ) (x : E3) : ‖cj3 ζ - embC x‖ = ‖ζ - embC x‖ := by
  have h : ∀ i, ‖(cj3 ζ - embC x) i‖ = ‖(ζ - embC x) i‖ := by
    intro i
    have : (cj3 ζ - embC x) i = (starRingEnd ℂ) ((ζ - embC x) i) := by simp [cj3, embC]
    rw [this, Complex.norm_conj]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).le.trans (norm_le_pi_norm _ i)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).ge.trans (norm_le_pi_norm _ i)

theorem cj3_mem {ζ : Fin 3 → ℂ} (h : ζ ∈ Eeta S δ) : cj3 ζ ∈ Eeta S δ := by
  simp only [Eeta, mem_iUnion, mem_ball, dist_eq_norm] at h ⊢
  obtain ⟨x, hx, h⟩ := h
  exact ⟨x, hx, by rw [cj3_sub]; exact h⟩

theorem conj_diff {F : (Fin 3 → ℂ) → ℂ} {ζ : Fin 3 → ℂ} (h : DifferentiableAt ℂ F (cj3 ζ)) :
    DifferentiableAt ℂ (fun ζ => (starRingEnd ℂ) (F (cj3 ζ))) ζ := by
  obtain ⟨F', hF⟩ := h
  let L : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => (starRingEnd ℂ) (F' (cj3 v))
      map_add' := fun u v => by
        have : cj3 (u + v) = cj3 u + cj3 v := by funext i; simp [cj3]
        rw [this, map_add, map_add]
      map_smul' := fun c v => by
        have : cj3 (c • v) = (starRingEnd ℂ) c • cj3 v := by funext i; simp [cj3]
        rw [this, map_smul]; simp }
  have hn : ∀ v, ‖cj3 v‖ = ‖v‖ := fun v => by
    have := cj3_sub v 0
    have e : embC (0 : E3) = 0 := by funext i; simp [embC]
    rwa [e, sub_zero, sub_zero] at this
  have hL : HasFDerivAt (fun ζ => (starRingEnd ℂ) (F (cj3 ζ))) (LinearMap.toContinuousLinearMap L) ζ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hF ⊢
    have ht : Filter.Tendsto cj3 (nhds 0) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [hn]; exact tendsto_norm_zero
    have h1 := hF.comp_tendsto ht
    refine Asymptotics.IsLittleO.of_norm_norm ?_
    have h2 := h1.norm_norm
    refine h2.congr (fun v => ?_) fun v => ?_
    · have e : cj3 (ζ + v) = cj3 ζ + cj3 v := by funext i; simp [cj3]
      have e2 : (LinearMap.toContinuousLinearMap L) v = (starRingEnd ℂ) (F' (cj3 v)) := rfl
      simp only [Function.comp_apply]
      rw [e, e2, ← map_sub, ← map_sub, Complex.norm_conj]
    · exact hn v
  exact hL.differentiableAt

/-- Real part. -/
theorem real (h : HExt S δ β M f F) :
    HExt S δ β M (fun x => ((f x).re : ℂ)) fun ζ => (1 / 2 : ℂ) * (F ζ + (starRingEnd ℂ) (F (cj3 ζ))) := by
  refine ⟨fun x hx => ?_, ?_, fun d' hd x hx ζ hζ => ?_⟩
  · have e : cj3 (embC x) = embC x := by funext i; simp [cj3, embC]
    beta_reduce
    rw [e, h.re x hx, Complex.add_conj]; push_cast; ring
  · refine (h.df.add fun ζ hζ => ?_).const_mul _
    exact (conj_diff ((h.df _ (cj3_mem hζ)).differentiableAt ((Eeta_open S δ).mem_nhds (cj3_mem hζ)))).differentiableWithinAt
  · have h1 := h.bd d' hd x hx ζ hζ
    have h2 := h.bd d' hd x hx (cj3 ζ) (by rw [cj3_sub]; exact hζ)
    rw [norm_mul]
    have h3 := norm_add_le (F ζ) ((starRingEnd ℂ) (F (cj3 ζ)))
    rw [Complex.norm_conj] at h3
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h4]; linarith

end HExt

/-! ## Regular waves -/

noncomputable def cRR (R : ℝ) : ℝ := Real.sqrt (2 / R ^ 3)

theorem hcC_num {R r d' : ℝ} (hR : 0 < R) (hr1 : R / 2 ≤ r) (hr2 : r ≤ R) (hd : 0 ≤ d') (l : ℕ) :
    64 / 9 * (2 * (l : ℝ) + 3) * ((r + 7 * d') / R) ^ (2 * l) / R ^ 3 * (((l : ℝ) + 1) ^ 3 / (4 * Real.pi) * Real.exp (128 * l * (d' / r))) ≤
      (cRR R * ((l : ℝ) + 1) ^ 2 * Real.exp (135 * l / R * d')) ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hpi := Real.pi_gt_three
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have h1 : ((r + 7 * d') / R) ^ (2 * l) ≤ Real.exp (14 * l / R * d') := by
    have h2 : (r + 7 * d') / R ≤ Real.exp (7 * d' / R) := by
      have := Real.add_one_le_exp (7 * d' / R)
      refine le_trans ?_ this
      rw [add_div]; have : r / R ≤ 1 := (div_le_one hR).mpr hr2
      linarith
    calc _ ≤ Real.exp (7 * d' / R) ^ (2 * l) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (128 * l * (d' / r)) ≤ Real.exp (256 * l / R * d') := by
    apply Real.exp_le_exp.mpr
    have h4 : d' / r ≤ 2 * d' / R := by
      rw [div_le_div_iff₀ hr0 hR]; nlinarith
    calc 128 * (l : ℝ) * (d' / r) ≤ 128 * l * (2 * d' / R) := by gcongr
      _ = _ := by ring
  have h5 : 64 / 9 * (2 * (l : ℝ) + 3) * (((l : ℝ) + 1) ^ 3 / (4 * Real.pi)) ≤ 2 * ((l : ℝ) + 1) ^ 4 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 64 / 9 * (2 * (l : ℝ) + 3) ≤ 2 * ((l : ℝ) + 1) * (4 * Real.pi) := by nlinarith
    calc _ ≤ 2 * ((l : ℝ) + 1) * (4 * Real.pi) * ((l : ℝ) + 1) ^ 3 := by gcongr
      _ = _ := by ring
  have e1 : (cRR R * ((l : ℝ) + 1) ^ 2 * Real.exp (135 * l / R * d')) ^ 2 =
      2 * ((l : ℝ) + 1) ^ 4 / R ^ 3 * (Real.exp (14 * l / R * d') * Real.exp (256 * l / R * d')) := by
    rw [mul_pow, mul_pow, cRR, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
    have : ((2 : ℕ) : ℝ) * (135 * l / R * d') = 14 * l / R * d' + 256 * l / R * d' := by push_cast; ring
    rw [this]; ring
  rw [e1]
  calc _ = (64 / 9 * (2 * (l : ℝ) + 3) * (((l : ℝ) + 1) ^ 3 / (4 * Real.pi))) / R ^ 3 *
        (((r + 7 * d') / R) ^ (2 * l) * Real.exp (128 * l * (d' / r))) := by ring
    _ ≤ _ := by gcongr

theorem embC_eq (x : E3) : embC x = fun i => (x i : ℂ) := rfl

theorem hcC_hext {k R δ : ℝ} (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1 / 2) (hδ : δ ≤ R / 200) {n : ℕ} (a : WI n) :
    HExt (Sc R) δ (135 * (a.1 : ℕ) / R) (cRR R * (((a.1 : ℕ) : ℝ) + 1) ^ 2) (fun x => (hx k R a x : ℂ)) (hcC k R a) := by
  refine ⟨fun x _ => hcC_real k R a x, (hcC_diff k R a).differentiableOn, fun d' hd x hxS ζ hζ => ?_⟩
  have hd0 : 0 ≤ d' := (norm_nonneg _).trans hζ.le
  have hr0 : 0 < ‖x‖ := by linarith [hxS.1]
  have h1 := hcC_bound hk hR hkR a (x := x) (δ := d') (norm_pos_iff.mp hr0) hd0 (by linarith [hxS.1])
    (by have : k * (‖x‖ + 7 * d') ≤ k * (2 * R) := by have := hxS.2; gcongr; linarith
        linarith) (ζ := ζ) (fun i => (norm_le_pi_norm (ζ - embC x) i).trans hζ.le)
  exact le_of_sq_le_sq (h1.trans (hcC_num hR hxS.1 hxS.2 hd0 a.1)) (by unfold cRR; positivity)

/-- Supremum bound for the columns in the ball (origin removed). -/
theorem hx_sup {k R : ℝ} (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1 / 2) {n : ℕ} (a : WI n) {x : E3} (hx0 : x ≠ 0) (hxR : ‖x‖ ≤ R) :
    |hx k R a x| ≤ cRR R * ((n : ℝ) + 1) ^ 2 := by
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h1 := hcC_bound hk hR hkR a (x := x) (δ := 0) hx0 le_rfl (by positivity)
    (by have : k * (‖x‖ + 7 * 0) ≤ k * R := by rw [mul_zero, add_zero]; gcongr
        linarith) (ζ := fun i => (x i : ℂ)) (fun i => by simp)
  rw [hcC_real, Complex.norm_real, Real.norm_eq_abs] at h1
  have hl : ((a.1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp a.1.2
  have h2 : ((‖x‖ + 7 * 0) / R) ^ (2 * (a.1 : ℕ)) ≤ ((R + 7 * 0) / R) ^ (2 * (a.1 : ℕ)) := by gcongr
  have h3 : Real.exp (128 * (a.1 : ℕ) * (0 / ‖x‖)) = Real.exp (128 * (a.1 : ℕ) * (0 / R)) := by simp
  have h4 := hcC_num hR (r := R) (d' := 0) (by linarith) le_rfl le_rfl a.1
  have h5 : |hx k R a x| ≤ cRR R * (((a.1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (135 * (a.1 : ℕ) / R * 0) := by
    refine le_of_sq_le_sq (h1.trans (le_trans ?_ h4)) (by unfold cRR; positivity)
    rw [h3]
    have := Real.pi_pos
    gcongr
  rw [mul_zero, Real.exp_zero, mul_one] at h5
  refine h5.trans ?_
  have : 0 ≤ cRR R := Real.sqrt_nonneg _
  gcongr

namespace FM
variable (F : FM) (n : ℕ)

/-- Coefficients of the field given by a source supported in `B_b`. -/
noncomputable def cf (ω s : WI n → ℂ) (g : XR F.R) (a : WI n) : ℂ := s a + ω a * F.hp n a g

noncomputable def fldC (ω s : WI n → ℂ) (g : XR F.R) (ζ : Fin 3 → ℂ) : ℂ :=
  ∑ a, F.cf n ω s g a * hcC F.k F.R a ζ + pair (muR F.R) (VcC F.k F.b F.R ζ) g

theorem fld_cf (ω s : WI n → ℂ) (g : XR F.R) (z : E3) :
    F.fld n ω s g z = ∑ a, F.cf n ω s g a * (hx F.k F.R a z : ℂ) + pair (muR F.R) (Vz F.k F.R z) g := by
  rw [fld, gz_pair, add_comm (pair _ _ g), ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [cf]; ring

/-- Extension of the fields, with a separate growth rate for each column. -/
theorem fld_hext (hbR : F.b ≤ F.R / 100) : ∃ δ C : ℝ, 0 < δ ∧ δ ≤ F.R / 200 ∧ 0 ≤ C ∧ ∀ (n : ℕ) (ω s : WI n → ℂ) (g : XR F.R), SupB F.b F.R g →
    HExt (Sc F.R) δ (135 * n / F.R) ((∑ a, ‖F.cf n ω s g a‖) * (cRR F.R * ((n : ℝ) + 1) ^ 2) + C * ‖g‖) (F.fld n ω s g) (F.fldC n ω s g) ∧
    ∀ Γ : ℝ, (∀ a, ‖F.cf n ω s g a‖ * Real.exp (135 * (a.1 : ℕ) / F.R * δ) ≤ Γ) →
      HExt (Sc F.R) δ 0 ((Fintype.card (WI n) : ℝ) * (Γ * (cRR F.R * ((n : ℝ) + 1) ^ 2)) + C * ‖g‖) (F.fld n ω s g) (F.fldC n ω s g) := by
  have hR := F.hR
  obtain ⟨δ, C, h1, h2, h3, h4, h5, h6⟩ := VcC_hol F.k hR hbR
  refine ⟨δ, C, h1, h2, h3, fun n ω s g hg => ?_⟩
  have hc0 : 0 ≤ cRR F.R := Real.sqrt_nonneg _
  have hV : HExt (Sc F.R) δ 0 (C * ‖g‖) (fun z => pair (muR F.R) (Vz F.k F.R z) g) (fun ζ => pair (muR F.R) (VcC F.k F.b F.R ζ) g) := by
    refine ⟨fun x hx => h6 x hx g hg, ((pair (muR F.R)).flip g).differentiable.comp_differentiableOn h4, fun d' hd x hx ζ hζ => ?_⟩
    rw [zero_mul, Real.exp_zero, mul_one]
    refine (pair_le _ _ _).trans ?_
    gcongr
    refine h5 ζ ?_
    simp only [Eeta, mem_iUnion, mem_ball, dist_eq_norm]
    exact ⟨x, hx, hζ.trans_le hd⟩
  have hln : ∀ a : WI n, ((a.1 : ℕ) : ℝ) ≤ n := fun a => by exact_mod_cast Nat.lt_succ_iff.mp a.1.2
  constructor
  · have hH := HExt.sum (S := Sc F.R) (δ := δ) (β := 135 * n / F.R) Finset.univ (M := fun a => ‖F.cf n ω s g a‖ * (cRR F.R * ((n : ℝ) + 1) ^ 2))
      (f := fun a x => F.cf n ω s g a * (hx F.k F.R a x : ℂ)) (F := fun a ζ => F.cf n ω s g a * hcC F.k F.R a ζ) fun a _ => by
        refine HExt.const_mul ((hcC_hext F.hk hR F.hkR h2 a).mono (by positivity) ?_ ?_) _
        · have := hln a; gcongr
        · have := hln a; gcongr
    rw [← Finset.sum_mul] at hH
    exact (hH.add (hV.mono (by positivity) le_rfl (by positivity))).congr fun x _ => F.fld_cf n ω s g x
  · intro Γ hΓ
    have hH := HExt.sum (S := Sc F.R) (δ := δ) (β := 0) Finset.univ (M := fun _ : WI n => Γ * (cRR F.R * ((n : ℝ) + 1) ^ 2))
      (f := fun a x => F.cf n ω s g a * (hx F.k F.R a x : ℂ)) (F := fun a ζ => F.cf n ω s g a * hcC F.k F.R a ζ) fun a _ => by
        have h7 := hcC_hext F.hk hR F.hkR h2 a
        refine ⟨fun x hx => by rw [h7.re x hx], h7.df.const_mul _, fun d' hd x hx ζ hζ => ?_⟩
        have hd0 : 0 ≤ d' := (norm_nonneg _).trans hζ.le
        rw [zero_mul, Real.exp_zero, mul_one, norm_mul]
        have h8 := h7.bd d' hd x hx ζ hζ
        have h9 := hln a
        have hΓ0 : 0 ≤ Γ := (by positivity : 0 ≤ ‖F.cf n ω s g a‖ * Real.exp (135 * (a.1 : ℕ) / F.R * δ)).trans (hΓ a)
        calc _ ≤ ‖F.cf n ω s g a‖ * (cRR F.R * ((n : ℝ) + 1) ^ 2 * Real.exp (135 * (a.1 : ℕ) / F.R * δ)) := by
              gcongr; refine h8.trans ?_; gcongr
          _ = (‖F.cf n ω s g a‖ * Real.exp (135 * (a.1 : ℕ) / F.R * δ)) * (cRR F.R * ((n : ℝ) + 1) ^ 2) := by ring
          _ ≤ _ := by gcongr; exact hΓ a
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hH
    exact (hH.add hV).congr fun x _ => F.fld_cf n ω s g x

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.VcC_hol
#print axioms PaperVerify.IM8.HExt.real
#print axioms PaperVerify.IM8.FM.fld_hext
