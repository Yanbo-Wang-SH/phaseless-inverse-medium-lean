import PaperVerify.IM8ExtC
import PaperVerify.IM8ExtE
import PaperVerify.IM8ExtG
import PaperVerify.PDE.HelmConv

/-!
# Exterior estimate H: a priori estimate for the exterior Dirichlet problem

**`ext_est`**: `Ω` a connected open set containing `|x| > R₀`, `∂Ω ⊆ Γ`, `|Γ| = 0`. An outgoing field `w = Φ*g` with
source outside `Ω` satisfies `sup_{Ω∩B_ρ}|w| ≤ C sup_Γ|w|`.
The proof uses compactness, energy truncation, Rellich's lemma and the maximum principle in a thin layer, and
replaces [CK, Thm 3.11].
-/

open MeasureTheory Metric Set Filter Laplacian InnerProductSpace
open PaperVerify.PDE
open scoped Real ENNReal RealInnerProductSpace ContDiff Topology ComplexConjugate

namespace PaperVerify.IM8

local notation "eb" => bas E3

theorem potF_conv (k : ℝ) (g : E3 → ℂ) : potF k g = conv k g := by
  funext x; unfold potF conv
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show PhiK k (x, z) * g z = Phi k (z - x) * g z
  rw [PhiK_symm, PhiK_eq_Phi]

theorem potF_c2 (k : ℝ) {g : E3 → ℂ} (hg : ContDiff ℝ 3 g) (hgc : HasCompactSupport g) :
    ContDiff ℝ 2 (potF k g) := by
  rw [potF_conv]; exact contDiff_conv fr3 k 2 (by exact_mod_cast hg) hgc

theorem potF_eq (k : ℝ) {g : E3 → ℂ} (hg : ContDiff ℝ 3 g) (hgc : HasCompactSupport g) (x : E3) :
    Δ (potF k g) x + (k : ℂ) ^ 2 * potF k g x = -g x := by
  rw [potF_conv]; exact helm_conv fr3 k hg hgc x

/-- **The normalized sequence tends to zero**. -/
theorem ext_seq {k : ℝ} (hk : 0 < k) {Ω Γ P : Set E3} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) {R0 : ℝ}
    (hR0 : 0 ≤ R0) (hbig : ∀ x : E3, R0 < ‖x‖ → x ∈ Ω) (hΓ : IsCompact Γ) (hΓ0 : volume Γ = 0)
    (hΓR : Γ ⊆ ball 0 R0) (hfr : frontier Ω ⊆ Γ) (hP : P ⊆ ball 0 R0) (hPΩ : Disjoint Ω P)
    {ρ : ℝ} (hρ : R0 + 6 ≤ ρ) {g : ℕ → E3 → ℂ} (hg : ∀ n, ContDiff ℝ 3 (g n)) (hgc : ∀ n, HasCompactSupport (g n))
    (hgP : ∀ n x, x ∉ P → g n x = 0) (hb : ∀ n, ∀ x ∈ Ω, ‖x‖ ≤ ρ → ‖potF k (g n) x‖ ≤ 1)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hΓs : ∀ n, ∀ x ∈ Γ, ‖potF k (g n) x‖ ≤ e n) :
    ∀ᶠ n in atTop, ∀ x ∈ Ω, ‖x‖ ≤ ρ → ‖potF k (g n) x‖ ≤ 1 / 2 := by
  set w : ℕ → E3 → ℂ := fun n => potF k (g n)
  have hw : ∀ n, ContDiff ℝ 2 (w n) := fun n => potF_c2 k (hg n) (hgc n)
  have hwe : ∀ n x, Δ (w n) x + (k : ℂ) ^ 2 * w n x = -g n x := fun n => potF_eq k (hg n) (hgc n)
  have h0 : ∀ n, ∀ x ∈ Ω, Δ (w n) x + (k : ℂ) ^ 2 * w n x = 0 := fun n x hx => by
    rw [hwe, hgP n x (hPΩ.notMem_of_mem_left hx), neg_zero]
  -- cutoff
  set f : ContDiffBump (0 : E3) := ⟨R0 + 2, R0 + 3, by linarith, by linarith⟩
  set ζ : E3 → ℂ := fun x => ((f x : ℝ) : ℂ)
  have hfC : ContDiff ℝ 2 (f : E3 → ℝ) := f.contDiff
  have hζ : ContDiff ℝ 2 ζ := (Complex.ofRealCLM.contDiff.comp hfC : ContDiff ℝ 2 fun x => ((f x : ℝ) : ℂ))
  have hζc : HasCompactSupport ζ := f.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have hin : ∀ x ∈ ball (0 : E3) (R0 + 2), ζ =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    show ((f y : ℝ) : ℂ) = 1
    rw [f.one_of_mem_closedBall (ball_subset_closedBall hy), Complex.ofReal_one]
  have hf0 : ∀ y, y ∉ closedBall (0 : E3) (R0 + 3) → f y = 0 := fun y hy =>
    f.zero_of_le_dist (by rw [mem_closedBall, not_le] at hy; exact hy.le)
  have hout : ∀ x, x ∉ closedBall (0 : E3) (R0 + 3) → ζ =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    show ((f y : ℝ) : ℂ) = 0
    rw [hf0 y hy, Complex.ofReal_zero]
  obtain ⟨C0, hC0, hlip⟩ := int_lip k one_pos
  have hgrad : ∀ n x, x ∈ closedBall (0 : E3) (R0 + 3) → x ∉ ball (0 : E3) (R0 + 2) →
      ‖w n x‖ ≤ C0 + 1 ∧ ‖fderiv ℝ (w n) x‖ ≤ C0 + 1 := by
    intro n x hx1 hx2
    rw [mem_closedBall_zero_iff] at hx1
    rw [mem_ball_zero_iff, not_lt] at hx2
    have hs : ∀ y ∈ ball x 1, y ∈ Ω ∧ ‖y‖ ≤ ρ := fun y hy => by
      rw [mem_ball, dist_eq_norm] at hy
      have a1 := norm_sub_norm_le x y
      have a2 := norm_sub_norm_le y x
      rw [norm_sub_rev] at a1
      exact ⟨hbig y (by linarith), by linarith⟩
    have h1 := (hlip x (w n) 1 zero_le_one (hw n) (fun y hy => h0 n y (hs y hy).1)
      fun y hy => hb n y (hs y hy).1 (hs y hy).2).2
    have h2 := hb n x (hs x (mem_ball_self one_pos)).1 (hs x (mem_ball_self one_pos)).2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C1, hC1, hT⟩ := Ts_bd hζ hζc
  set H := C1 * (C0 + 1)
  have hH : 0 ≤ H := by positivity
  set h : ℕ → E3 → ℂ := fun n => Ts ζ (w n)
  have hh0 : ∀ n z, z ∉ ball (0 : E3) (R0 + 4) → h n z = 0 := fun n z hz =>
    Ts_zero (hout z fun hc => hz (closedBall_subset_ball (by linarith) hc))
  have hhb : ∀ n z, ‖h n z‖ ≤ H := by
    intro n z
    by_cases h1 : z ∈ closedBall (0 : E3) (R0 + 3)
    · by_cases h2 : z ∈ ball (0 : E3) (R0 + 2)
      · show ‖Ts ζ (w n) z‖ ≤ H
        rw [Ts_zero (hin z h2), norm_zero]; exact hH
      · exact hT (w n) z _ (by positivity) (hgrad n z h1 h2).1 (hgrad n z h1 h2).2
    · show ‖Ts ζ (w n) z‖ ≤ H
      rw [Ts_zero (hout z h1), norm_zero]; exact hH
  have hcut : ∀ n x, srcF k (fun _ => 0) (fun y => ζ y * w n y) x = g n x - h n x := by
    intro n x
    rw [src_cut hζ (hw n), hwe]
    by_cases hx : x ∈ P
    · rw [(hin x (ball_subset_ball (by linarith) (hP hx))).self_of_nhds]; simp only [h]; ring
    · rw [hgP n x hx]; simp only [h]; ring
  have hhc : ∀ n, Continuous (h n) := fun n => by
    have h1 : h n = fun x => g n x - srcF k (fun _ => 0) (fun y => ζ y * w n y) x := by
      funext x; rw [hcut]; ring
    rw [h1]; exact (hg n).continuous.sub (srcF_cont continuous_const (hζ.mul (hw n)))
  -- `(1-ζ)w = Φ*h`
  have hrep : ∀ n x, (1 - ζ x) * w n x = potF k (h n) x := by
    intro n x
    have h1 := rep_v (k := k) (q := fun _ => 0) (hζ.mul (hw n)) hζc.mul_right x
    have h2 : potF k (fun z => 0 * (ζ z * w n z) + srcF k (fun _ => 0) (fun y => ζ y * w n y) z) x =
        potF k (g n) x - potF k (h n) x := by
      set β := max (R0 + 4) (‖x‖ + 1)
      obtain ⟨Cp, -, hpb⟩ := pot_bound (R := β) (β := β) (by positivity) (by positivity)
      obtain ⟨Bg, hBg⟩ := (hgc n).exists_bound_of_continuous (hg n).continuous
      have hxβ : x ∈ ball (0 : E3) β := by
        rw [mem_ball_zero_iff]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have i1 := (hpb k (g n) Bg ((norm_nonneg _).trans (hBg 0)) (hg n).continuous.aestronglyMeasurable hBg
        (fun z hz => hgP n z fun hc => hz (ball_subset_ball (by linarith [le_max_left (R0 + 4) (‖x‖ + 1)]) (hP hc)))
        x hxβ).1
      have i2 := (hpb k (h n) H hH (hhc n).aestronglyMeasurable (hhb n)
        (fun z hz => hh0 n z fun hc => hz (ball_subset_ball (le_max_left _ _) hc)) x hxβ).1
      unfold potF
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show PhiK k (x, z) * (0 * (ζ z * w n z) + srcF k (fun _ => 0) (fun y => ζ y * w n y) z) = _
      rw [hcut]; ring
    rw [h2] at h1
    linear_combination -h1
  -- the flux tends to zero
  set χ : E3 → ℝ := fun x => 1 - (1 - f x) ^ 2
  have hχ : ContDiff ℝ 2 χ := contDiff_const.sub ((contDiff_const.sub hfC).pow 2)
  have hχs : ∀ x, x ∉ closedBall (0 : E3) (R0 + 3) → χ x = 0 := fun x hx => by simp only [χ, hf0 x hx]; norm_num
  have hχc : HasCompactSupport χ := HasCompactSupport.intro (isCompact_closedBall 0 (R0 + 3)) hχs
  have hχt : tsupport χ ⊆ closedBall 0 (R0 + 3) := closure_minimal (fun x hx => by
    by_contra hc; exact hx (hχs x hc)) isClosed_closedBall
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => by
    have a1 : 0 ≤ f x := f.nonneg
    have a2 : f x ≤ 1 := f.le_one
    constructor
    · show 0 ≤ 1 - (1 - f x) ^ 2; nlinarith
    · show 1 - (1 - f x) ^ 2 ≤ 1; nlinarith [sq_nonneg (1 - f x)]
  have hdχ : ∀ x v, fderiv ℝ χ x v = 2 * (1 - f x) * fderiv ℝ (f : E3 → ℝ) x v := by
    intro x v
    have d1 : HasFDerivAt (f : E3 → ℝ) (fderiv ℝ (f : E3 → ℝ) x) x := ((hfC.differentiable (by norm_num)) x).hasFDerivAt
    have d2 := ((d1.const_sub 1).pow 2).const_sub 1
    have d3 : HasFDerivAt χ _ x := d2
    rw [d3.fderiv]; simp
  have hdζ : ∀ x v, fderiv ℝ ζ x v = ((fderiv ℝ (f : E3 → ℝ) x v : ℝ) : ℂ) := by
    intro x v
    have d1 : HasFDerivAt (f : E3 → ℝ) (fderiv ℝ (f : E3 → ℝ) x) x := ((hfC.differentiable (by norm_num)) x).hasFDerivAt
    have d2 : HasFDerivAt ζ (Complex.ofRealCLM.comp (fderiv ℝ (f : E3 → ℝ) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x d1
    rw [d2.fderiv]; rfl
  have hΔζ : ∀ x, (Δ ζ x).im = 0 := by
    intro x
    have : Δ ζ x = ((Δ (f : E3 → ℝ) x : ℝ) : ℂ) := by
      have h1 := (hfC.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
      exact h1
    rw [this, Complex.ofReal_im]
  obtain ⟨D1, hD1⟩ := (hχc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hχ.continuous_fderiv (by norm_num))
  have hD0 : 0 ≤ D1 := (norm_nonneg _).trans (hD1 0)
  set G := ∑ i, D1 * ‖eb i‖ * ((C0 + 1) * ‖eb i‖)
  have hG : 0 ≤ G := Finset.sum_nonneg fun i _ => by positivity
  have hflux : Tendsto (fun n => ∫ η : S2, ‖farG k (h n) η‖ ^ 2 ∂sigma2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set τ := k / (8 * π ^ 2) * ε / 4
    have hτ : 0 < τ := by positivity
    obtain ⟨e0, he0, hfs⟩ := flux_small (k := k) hG hΩ hχ hχc hχ01 hτ
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp (he.eventually (gt_mem_nhds he0)))
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hfs (w n) (hw n) (h0 n)
      (fun x hx hxt => hb n x hx (by have := mem_closedBall_zero_iff.mp (hχt hxt); linarith))
      (fun x _ => by
        by_cases hx1 : x ∈ closedBall (0 : E3) (R0 + 3)
        · by_cases hx2 : x ∈ ball (0 : E3) (R0 + 2)
          · have h2 : fderiv ℝ χ x = 0 := by
              have h3 : χ =ᶠ[𝓝 x] fun _ => 1 := by
                filter_upwards [isOpen_ball.mem_nhds hx2] with y hy
                have : f y = 1 := f.one_of_mem_closedBall (ball_subset_closedBall hy)
                simp only [χ, this]; norm_num
              rw [h3.fderiv_eq]; simp
            simpa [h2] using hG
          · refine Finset.sum_le_sum fun i _ => ?_
            have a1 : |fderiv ℝ χ x (eb i)| ≤ D1 * ‖eb i‖ := by
              rw [← Real.norm_eq_abs]
              exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hD1 x) (norm_nonneg _))
            have a2 : ‖fderiv ℝ (w n) x (eb i)‖ ≤ (C0 + 1) * ‖eb i‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hgrad n x hx1 hx2).2 (norm_nonneg _))
            exact mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
        · have h2 : fderiv ℝ χ x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hh => hx1 (hχt (tsupport_fderiv_subset ℝ hh))
          simpa [h2] using hG)
      (fun x hx => (hΓs n x (hfr hx)).trans_lt (hN n hn))
    -- identity
    have hhcs : HasCompactSupport (h n) := HasCompactSupport.intro (isCompact_closedBall 0 (R0 + 4))
      fun z hz => hh0 n z fun hc => hz (ball_subset_closedBall hc)
    have hhL : MemLp (h n) 2 := (hhc n).memLp_of_hasCompactSupport hhcs
    have h2 := flux_A (k := k) hhL (hh0 n) (U := potF k (h n)) fun _ => rfl
    have hWc : Continuous fun x => potF k (h n) x := by
      have : (fun x => potF k (h n) x) = fun x => (1 - ζ x) * w n x := by funext x; rw [hrep]
      rw [this]; exact (continuous_const.sub hζ.continuous).mul (hw n).continuous
    have hIi : Integrable fun x => potF k (h n) x * conj (h n x) :=
      (hWc.mul (Complex.continuous_conj.comp (hhc n))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hhcs fun x hx => by
          show potF k (h n) x * conj (h n x) = 0
          rw [image_eq_zero_of_notMem_tsupport hx, map_zero, mul_zero])
    have hpt : ∀ x, (potF k (h n) x * conj (h n x)).im = -(Ω.indicator (fun x => (SS χ (w n) x).im) x) := by
      intro x
      have hSx : Ω.indicator (fun x => (SS χ (w n) x).im) x = (SS χ (w n) x).im := by
        by_cases hx : x ∈ Ω
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          have hxR : ‖x‖ ≤ R0 := by by_contra hc; exact hx (hbig x (not_le.mp hc))
          have h3 : χ =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : E3) (R0 + 2) by
              rw [mem_ball_zero_iff]; linarith)] with y hy
            have : f y = 1 := f.one_of_mem_closedBall (ball_subset_closedBall hy)
            simp only [χ, this]; norm_num
          have h4 : fderiv ℝ χ x = 0 := by rw [h3.fderiv_eq]; simp
          unfold SS; simp [h4]
      rw [hSx, ← hrep]
      have e1 : (1 - ζ x) * w n x * conj (h n x) =
          conj ((((1 - f x : ℝ) : ℂ)) * (conj (w n x) * h n x)) := by
        simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, ζ]; push_cast; ring
      have e2 : ((1 - f x : ℝ) : ℂ) * (conj (w n x) * h n x) =
          SS χ (w n) x + ((1 - f x : ℝ) : ℂ) * (((‖w n x‖ ^ 2 : ℝ) : ℂ) * Δ ζ x) := by
        have cm : conj (w n x) * w n x = ((‖w n x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [← cm]
        simp only [h, Ts, SS, hdχ, hdζ]
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; ring
        · ring
      rw [e1, Complex.conj_im, e2, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hΔζ]
      ring
    have h3 : (∫ x, potF k (h n) x * conj (h n x)).im = -∫ x, Ω.indicator (fun x => (SS χ (w n) x).im) x := by
      have : ∫ x, (potF k (h n) x * conj (h n x)).im = (∫ x, potF k (h n) x * conj (h n x)).im :=
        Complex.imCLM.integral_comp_comm hIi
      rw [← this, ← integral_neg]
      exact integral_congr_ae (Eventually.of_forall hpt)
    have h4 := congrArg Complex.im h2
    rw [kap_im, Complex.sub_im, Complex.conj_im, h3] at h4
    have h5 : 0 ≤ ∫ η : S2, ‖farG k (h n) η‖ ^ 2 ∂sigma2 := integral_nonneg fun _ => by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h5]
    have h6 := (abs_le.mp h1).1
    have h7 : k / (8 * π ^ 2) * ∫ η : S2, ‖farG k (h n) η‖ ^ 2 ∂sigma2 ≤ k / (8 * π ^ 2) * (ε / 2) := by
      have : k / (8 * π ^ 2) * (ε / 2) = 2 * τ := by simp only [τ]; ring
      rw [this, h4]; linarith
    have h8 := le_of_mul_le_mul_left h7 (by positivity)
    linarith
  -- convergence to zero far away
  have hfar : ∀ x : E3, R0 + 4 < ‖x‖ → Tendsto (fun n => w n x) atTop (𝓝 0) := by
    intro x hx
    have h1 := rell_seq hk (by linarith : (0 : ℝ) ≤ R0 + 4) (fun n => (hhc n).aestronglyMeasurable) hhb hh0 hflux hx
    refine h1.congr fun n => ?_
    rw [← hrep, (hout x (by rw [mem_closedBall_zero_iff]; linarith)).self_of_nhds]; ring
  -- pointwise convergence to zero in `Ω`
  set Z : Set E3 := {x | ∀ᶠ z in 𝓝 x, Tendsto (fun n => w n z) atTop (𝓝 0)}
  have hZo : IsOpen Z := isOpen_setOf_eventually_nhds
  have hZfar : ∀ x : E3, R0 + 4 < ‖x‖ → x ∈ Z := fun x hx => by
    show ∀ᶠ z in 𝓝 x, Tendsto (fun n => w n z) atTop (𝓝 0)
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz using hfar z hz
  have hstep : ∀ p ∈ Ω, p ∈ closure Z → p ∈ Z := by
    intro p hp hpc
    rcases lt_or_ge (R0 + 4) ‖p‖ with h1 | h1
    · exact hZfar p h1
    have hO : IsOpen (Ω ∩ ball 0 ρ) := hΩ.inter isOpen_ball
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO p ⟨hp, by rw [mem_ball_zero_iff]; linarith⟩
    obtain ⟨s, hs, hl⟩ := loc_seq p hr zero_le_one hw (fun n x hx => h0 n x (hsub hx).1)
      fun n x hx => hb n x (hsub hx).1 (mem_ball_zero_iff.mp (hsub hx).2).le
    obtain ⟨a, haZ, ha⟩ := Metric.mem_closure_iff.mp hpc s hs
    show ∀ᶠ z in 𝓝 p, Tendsto (fun n => w n z) atTop (𝓝 0)
    filter_upwards [ball_mem_nhds p hs] with x hx
    exact hl a (by rw [mem_ball, dist_comm]; exact ha) haZ x hx
  have hsubZ : Ω ⊆ Z := by
    obtain ⟨v, hv⟩ := exists_norm_eq E3 (by linarith : (0 : ℝ) ≤ R0 + 5)
    exact hΩc.subset_of_closure_inter_subset hZo ⟨v, hbig v (by linarith), hZfar v (by linarith)⟩
      fun p hp => hstep p hp.2 hp.1
  have hpt : ∀ x ∈ Ω, Tendsto (fun n => w n x) atTop (𝓝 0) := fun x hx =>
    (hsubZ hx : ∀ᶠ z in 𝓝 x, Tendsto (fun n => w n z) atTop (𝓝 0)).self_of_nhds
  -- bound on a large ball
  obtain ⟨Cp, hCp, hpb⟩ := pot_bound (R := ρ + 2) (β := R0 + 4) (by linarith) (by linarith)
  set M := max 1 (Cp * H)
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  have hbM : ∀ n, ∀ x ∈ Ω ∩ ball 0 (ρ + 2), ‖w n x‖ ≤ M := by
    rintro n x ⟨hx, hx2⟩
    rcases le_or_gt ‖x‖ ρ with h1 | h1
    · exact (hb n x hx h1).trans (le_max_left _ _)
    · have h2 := (hpb k (h n) H hH (hhc n).aestronglyMeasurable (hhb n) (hh0 n) x hx2).2
      rw [← hrep, (hout x (by rw [mem_closedBall_zero_iff]; linarith)).self_of_nhds, sub_zero, one_mul] at h2
      exact h2.trans (le_max_right _ _)
  -- thin layer
  obtain ⟨δ, hδ, hthin⟩ := thin_max k hΓ hΓ0
  set δ' := min (δ / 2) 1
  have hδ' : 0 < δ' := lt_min (by positivity) one_pos
  set K2 := (closure Ω ∩ closedBall 0 ρ) ∩ (thickening δ' Γ)ᶜ
  have hK2 : IsCompact K2 :=
    ((isCompact_closedBall (0 : E3) ρ).inter_left isClosed_closure).inter_right isOpen_thickening.isClosed_compl
  have hcl : ∀ x ∈ closure Ω, x ∉ Ω → x ∈ Γ := fun x h1 h2 => hfr (by rw [hΩ.frontier_eq]; exact ⟨h1, h2⟩)
  have hK2Ω : K2 ⊆ Ω ∩ ball 0 (ρ + 2) := by
    rintro x ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, closedBall_subset_ball (by linarith) h2⟩
    by_contra hc
    exact h3 (self_subset_thickening hδ' Γ (hcl x h1 hc))
  have hun := unif_seq hK2 (hΩ.inter isOpen_ball) hK2Ω hM hw (fun n x hx => h0 n x hx.1) hbM
    (fun x hx => hpt x hx.1) (by norm_num : (0 : ℝ) < 1 / 3)
  filter_upwards [hun, he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with n hn1 hn2 x hx hxρ
  by_cases hxt : x ∈ thickening δ' Γ
  · have h1 := hthin (Ω ∩ thickening δ' Γ) (w n) (1 / 3) (hΩ.inter isOpen_thickening)
      (inter_subset_right.trans (thickening_mono ((min_le_left _ _).trans (by linarith)) Γ)) (hw n)
      (fun y hy => h0 n y hy.1) (fun y hy => by
        rw [(hΩ.inter isOpen_thickening).frontier_eq] at hy
        have hyc : y ∈ closure Ω := closure_mono inter_subset_left hy.1
        have hyt : y ∈ cthickening δ' Γ :=
          closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening (closure_mono inter_subset_right hy.1)
        by_cases hyΩ : y ∈ Ω
        · refine hn1 y ⟨⟨hyc, ?_⟩, fun hc => hy.2 ⟨hyΩ, hc⟩⟩
          have hy' : y ∈ ⋃ x ∈ Γ, closedBall x δ' := by
            rw [← hΓ.cthickening_eq_biUnion_closedBall hδ'.le]; exact hyt
          obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy'
          have a1 := mem_ball_zero_iff.mp (hΓR hz)
          have a2 : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
          rw [mem_closedBall, dist_eq_norm] at hyz
          rw [mem_closedBall_zero_iff]
          linarith [min_le_right (δ / 2) 1]
        · exact (hΓs n y (hcl y hyc hyΩ)).trans hn2.le) x ⟨hx, hxt⟩
    have h2 : ‖w n x‖ ^ 2 ≤ (1 / 2) ^ 2 := h1.trans (by norm_num)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp h2
  · exact (hn1 x ⟨⟨subset_closure hx, by rwa [mem_closedBall_zero_iff]⟩, hxt⟩).trans (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **Exterior Dirichlet estimate** (replaces [CK, Thm 3.11]). -/
theorem ext_est {k : ℝ} (hk : 0 < k) {Ω Γ P : Set E3} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) {R0 : ℝ}
    (hR0 : 0 ≤ R0) (hbig : ∀ x : E3, R0 < ‖x‖ → x ∈ Ω) (hΓ : IsCompact Γ) (hΓ0 : volume Γ = 0)
    (hΓR : Γ ⊆ ball 0 R0) (hfr : frontier Ω ⊆ Γ) (hP : P ⊆ ball 0 R0) (hPΩ : Disjoint Ω P) (ρ0 : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E3 → ℂ) (ε : ℝ), ContDiff ℝ 3 g → HasCompactSupport g → (∀ x, x ∉ P → g x = 0) →
      0 ≤ ε → (∀ x ∈ Γ, ‖potF k g x‖ ≤ ε) → ∀ x ∈ Ω, ‖x‖ ≤ ρ0 → ‖potF k g x‖ ≤ C * ε := by
  set ρ := max ρ0 (R0 + 6)
  by_contra hcon
  push Not at hcon
  choose g ε hg hgc hgP hε hΓs x hxΩ hxρ hbig2 using fun n : ℕ => hcon (n : ℝ) (Nat.cast_nonneg n)
  set Q := closure Ω ∩ closedBall (0 : E3) ρ
  have hQ : IsCompact Q := (isCompact_closedBall (0 : E3) ρ).inter_left isClosed_closure
  have hxQ : ∀ n, x n ∈ Q := fun n => ⟨subset_closure (hxΩ n), by
    rw [mem_closedBall_zero_iff]; exact (hxρ n).trans (le_max_left _ _)⟩
  have hcw : ∀ n, Continuous (potF k (g n)) := fun n => (potF_c2 k (hg n) (hgc n)).continuous
  choose z hzQ hzm using fun n => hQ.exists_isMaxOn ⟨x n, hxQ n⟩ ((hcw n).norm.continuousOn)
  set m : ℕ → ℝ := fun n => ‖potF k (g n) (z n)‖
  have hmx : ∀ n, ∀ y ∈ Q, ‖potF k (g n) y‖ ≤ m n := fun n y hy => hzm n hy
  have hm1 : ∀ n : ℕ, (n : ℝ) * ε n < m n := fun n => (hbig2 n).trans_le (hmx n _ (hxQ n))
  have hm0 : ∀ n, 0 < m n := fun n => (mul_nonneg (Nat.cast_nonneg n) (hε n)).trans_lt (hm1 n)
  set g' : ℕ → E3 → ℂ := fun n y => (((m n)⁻¹ : ℝ) : ℂ) * g n y
  have hpot : ∀ n y, ‖potF k (g' n) y‖ = (m n)⁻¹ * ‖potF k (g n) y‖ := by
    intro n y
    have : potF k (g' n) y = (((m n)⁻¹ : ℝ) : ℂ) * potF k (g n) y := by
      unfold potF; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [g']; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hm0 n))]
  have hΓ' : ∀ n, ∀ y ∈ Γ, ‖potF k (g' n) y‖ ≤ (m n)⁻¹ * ε n := fun n y hy => by
    rw [hpot]; exact mul_le_mul_of_nonneg_left (hΓs n y hy) (inv_pos.mpr (hm0 n)).le
  have he : Tendsto (fun n => (m n)⁻¹ * ε n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (inv_pos.mpr (hm0 n)).le (hε n)) ?_
      tendsto_inv_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [inv_mul_le_iff₀ (hm0 n), ← div_eq_mul_inv, le_div_iff₀ hn', mul_comm]
    exact (hm1 n).le
  have hev := ext_seq hk hΩ hΩc hR0 hbig hΓ hΓ0 hΓR hfr hP hPΩ (le_max_right ρ0 (R0 + 6)) (g := g')
    (fun n => contDiff_const.mul (hg n)) (fun n => (hgc n).mul_left)
    (fun n y hy => by simp only [g', hgP n y hy, mul_zero])
    (fun n y hy hyρ => by
      rw [hpot, inv_mul_le_iff₀ (hm0 n), mul_one]
      exact hmx n y ⟨subset_closure hy, by rwa [mem_closedBall_zero_iff]⟩) he hΓ'
  obtain ⟨n, hn1, hn2⟩ := (hev.and (he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have h1 : ‖potF k (g' n) (z n)‖ = 1 := by rw [hpot]; exact inv_mul_cancel₀ (hm0 n).ne'
  have h2 : ‖potF k (g' n) (z n)‖ ≤ 1 / 2 := by
    by_cases hz : z n ∈ Ω
    · exact hn1 _ hz (mem_closedBall_zero_iff.mp (hzQ n).2)
    · exact (hΓ' n _ (hfr (by rw [hΩ.frontier_eq]; exact ⟨(hzQ n).1, hz⟩))).trans hn2.le
  rw [h1] at h2; norm_num at h2

end PaperVerify.IM8

#print axioms PaperVerify.IM8.ext_est
