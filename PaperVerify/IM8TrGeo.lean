import PaperVerify.IM8GridSphere
import PaperVerify.IM8TubeStrip
import PaperVerify.IM8TraceStep1
import PaperVerify.IM8E3

/-!
# Geometric part of lem:trace, Step 1

* `exists_perp`: `ℝ³` contains a unit vector orthogonal to two given vectors; **`exists_frame3`**: for two points
  `x₀, x` on the sphere there is an orthonormal frame `n, e₁, e₂` with `x₀ = rn`,
  `x = r(cos θ n + sin θ e₁)`, `|θ| ≤ π`;
* `Gc`: the extension in the projection chart, `G(z,y) = F(ze₁ + ye₂ + (r²-z²-y²)^{1/2}n)`; `Gc_tube`: `F`
  holomorphic and bounded in the `d`-tube of the real sphere ⇒ `G` holomorphic and bounded in each variable separately.
-/

open Metric Set
open scoped RealInnerProductSpace

namespace PaperVerify.IM8

theorem exists_perp (a b : E3) : ∃ v : E3, ‖v‖ = 1 ∧ ⟪v, a⟫ = 0 ∧ ⟪v, b⟫ = 0 := by
  set W : Submodule ℝ E3 := Submodule.span ℝ {a, b} with hW
  have h1 : Module.finrank ℝ W ≤ 2 := by
    refine (finrank_span_le_card (R := ℝ) ({a, b} : Set E3)).trans ?_
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact Finset.card_le_two
  have h2 : Wᗮ ≠ ⊥ := by
    intro h
    have h3 := W.finrank_add_finrank_orthogonal
    rw [h, finrank_bot] at h3
    have : Module.finrank ℝ E3 = 3 := by simp
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  have hu1 : ∀ c ∈ W, ⟪u, c⟫ = 0 := fun c hc => by rw [real_inner_comm]; exact hu c hc
  refine ⟨‖u‖⁻¹ • u, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  · rw [real_inner_smul_left, hu1 a (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_left, hu1 b (Submodule.subset_span (by simp)), mul_zero]

/-- Orthonormal frame. -/
structure Fr (n e1 e2 : E3) : Prop where
  nn : ⟪n, n⟫ = 1
  h11 : ⟪e1, e1⟫ = 1
  h22 : ⟪e2, e2⟫ = 1
  n1 : ⟪n, e1⟫ = 0
  n2 : ⟪n, e2⟫ = 0
  h12 : ⟪e1, e2⟫ = 0

theorem exists_frame3 {r : ℝ} (hr : 0 < r) {x0 x : E3} (h0 : ‖x0‖ = r) (hx : ‖x‖ = r) :
    ∃ n e1 e2 : E3, Fr n e1 e2 ∧ x0 = r • n ∧ ∃ θ ∈ Icc (-Real.pi) Real.pi, x = r • (Real.cos θ • n + Real.sin θ • e1) := by
  obtain ⟨n, hn⟩ : ∃ n : E3, n = r⁻¹ • x0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : E3, y = r⁻¹ • x := ⟨_, rfl⟩
  have hn1 : ‖n‖ = 1 := by rw [hn, norm_smul, h0, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hy1 : ‖y‖ = 1 := by rw [hy, norm_smul, hx, norm_inv, Real.norm_eq_abs, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn1]; norm_num
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy1]; norm_num
  have hx0 : x0 = r • n := by erw [hn, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hxy : x = r • y := by erw [hy, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  set c := ⟪n, y⟫ with hc
  have hc1 : |c| ≤ 1 := by have := abs_real_inner_le_norm n y; rwa [hn1, hy1, one_mul] at this
  obtain ⟨hcl, hcu⟩ := abs_le.mp hc1
  set v : E3 := y - c • n with hv
  have hvn : ⟪n, v⟫ = 0 := by rw [hv, inner_sub_right, real_inner_smul_right, hnn, ← hc]; ring
  have hvv : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hnn, hyy, real_inner_comm n y, ← hc]; ring
  obtain ⟨e1, he1, he1n, hve⟩ : ∃ e1 : E3, ‖e1‖ = 1 ∧ ⟪n, e1⟫ = 0 ∧ v = ‖v‖ • e1 := by
    by_cases hv0 : v = 0
    · obtain ⟨u, hu1, hu2, -⟩ := exists_perp n n
      exact ⟨u, hu1, by rw [real_inner_comm]; exact hu2, by rw [hv0]; simp⟩
    · have : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
      refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]
      · rw [real_inner_smul_right, hvn, mul_zero]
      · erw [smul_smul, mul_inv_cancel₀ this, one_smul]
  obtain ⟨e2, he2, he2n, he21⟩ := exists_perp n e1
  refine ⟨n, e1, e2, ⟨hnn, by rw [real_inner_self_eq_norm_sq, he1]; norm_num, by rw [real_inner_self_eq_norm_sq, he2]; norm_num,
    he1n, by rw [real_inner_comm]; exact he2n, by rw [real_inner_comm]; exact he21⟩, hx0, Real.arccos c,
    ⟨by have := Real.arccos_nonneg c; have := Real.pi_pos; linarith, Real.arccos_le_pi c⟩, ?_⟩
  rw [Real.cos_arccos hcl hcu, Real.sin_arccos, ← hvv, Real.sqrt_sq (norm_nonneg _), ← hve, hxy, hv]
  congr 1; abel

noncomputable def csq2 (r : ℝ) (z y : ℂ) : ℂ := ((r : ℂ) ^ 2 - z ^ 2 - y ^ 2) ^ ((1 / 2 : ℂ))

/-- Point in the projection chart. -/
noncomputable def Zp (n e1 e2 : E3) (r : ℝ) (z y : ℂ) : Fin 3 → ℂ :=
  fun i => z * e1 i + y * e2 i + csq2 r z y * n i

theorem half_re_nonneg (w : ℂ) : 0 ≤ (w ^ ((1 / 2 : ℂ))).re := by
  by_cases h : w = 0
  · rw [h, Complex.zero_cpow (by norm_num)]; rfl
  · rw [Complex.cpow_def_of_ne_zero h, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have h1 := Complex.neg_pi_lt_arg w
    have h2 := Complex.arg_le_pi w
    have e : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
      have : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.im_mul_ofReal, Complex.log_im]; ring
    rw [e]; constructor <;> linarith

theorem csq2_near {r : ℝ} (hr : 0 < r) (z y : ℂ) : ‖csq2 r z y - r‖ ≤ (‖z‖ ^ 2 + ‖y‖ ^ 2) / r := by
  set w := csq2 r z y with hw
  have h1 : w ^ 2 = (r : ℂ) ^ 2 - z ^ 2 - y ^ 2 := by
    rw [hw, csq2, one_div]; exact Complex.cpow_nat_inv_pow _ two_ne_zero
  have h2 : (w - r) * (w + r) = -(z ^ 2 + y ^ 2) := by linear_combination h1
  have h3 : r ≤ ‖w + r‖ := by
    have : (w + r).re ≤ ‖w + r‖ := Complex.re_le_norm _
    have h4 : 0 ≤ w.re := half_re_nonneg _
    rw [Complex.add_re, Complex.ofReal_re] at this; linarith
  have h5 : ‖w - r‖ * ‖w + r‖ ≤ ‖z‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [← norm_mul, h2, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow]
  rw [le_div_iff₀ hr]
  exact (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans h5

theorem csq2_real {r x y : ℝ} (h : 0 ≤ r ^ 2 - x ^ 2 - y ^ 2) : csq2 r x y = (Real.sqrt (r ^ 2 - x ^ 2 - y ^ 2) : ℂ) := by
  have e : (r : ℂ) ^ 2 - (x : ℂ) ^ 2 - (y : ℂ) ^ 2 = ((r ^ 2 - x ^ 2 - y ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [csq2, e, Real.sqrt_eq_rpow, Complex.ofReal_cpow h]; push_cast; rfl

theorem comp_le {n : E3} (h : ⟪n, n⟫ = 1) (i : Fin 3) : ‖(n i : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  have h1 : ‖n‖ = 1 := by rw [norm_eq_sqrt_real_inner, h, Real.sqrt_one]
  rw [← h1]; exact PiLp.norm_apply_le n i

theorem Zp_near {n e1 e2 : E3} (hF : Fr n e1 e2) {r ϱ d : ℝ} (hr : 0 < r) (hϱ : 0 < ϱ) (hϱr : ϱ ≤ r / 4) (hϱd : 8 * ϱ ≤ d)
    {z y : ℂ} (hz : ‖z‖ ≤ ϱ) (hy : ‖y‖ ≤ ϱ) : ‖Zp n e1 e2 r z y - fun i => (((r • n) i : ℝ) : ℂ)‖ < d := by
  have h1 := csq2_near hr z y
  have h2 : (‖z‖ ^ 2 + ‖y‖ ^ 2) / r ≤ ϱ := by
    rw [div_le_iff₀ hr]
    have : ‖z‖ ^ 2 ≤ ϱ ^ 2 := by gcongr
    have : ‖y‖ ^ 2 ≤ ϱ ^ 2 := by gcongr
    nlinarith
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (r := 3 * ϱ) (by positivity)).mpr fun i => ?_) (by linarith)
  have e : (Zp n e1 e2 r z y - fun i => (((r • n) i : ℝ) : ℂ)) i = z * e1 i + y * e2 i + (csq2 r z y - r) * n i := by
    simp only [Pi.sub_apply, Zp, PiLp.smul_apply, smul_eq_mul]; push_cast; ring
  rw [e]
  have a1 := comp_le hF.h11 i
  have a2 := comp_le hF.h22 i
  have a3 := comp_le hF.nn i
  calc _ ≤ ‖z‖ * ‖(e1 i : ℂ)‖ + ‖y‖ * ‖(e2 i : ℂ)‖ + ‖csq2 r z y - r‖ * ‖(n i : ℂ)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · rw [norm_mul, norm_mul]
        · rw [norm_mul]
    _ ≤ ϱ * 1 + ϱ * 1 + ϱ * 1 := by have := h1.trans h2; gcongr
    _ = _ := by ring

theorem csq2_slit {r ϱ : ℝ} (hr : 0 < r) (hϱr : ϱ ≤ r / 4) {z y : ℂ} (hz : ‖z‖ ≤ ϱ) (hy : ‖y‖ ≤ ϱ) :
    (r : ℂ) ^ 2 - z ^ 2 - y ^ 2 ∈ Complex.slitPlane := by
  left
  have h0 : 0 ≤ ϱ := (norm_nonneg _).trans hz
  have h1 : (z ^ 2).re ≤ ϱ ^ 2 := (Complex.re_le_norm _).trans (by rw [norm_pow]; gcongr)
  have h2 : (y ^ 2).re ≤ ϱ ^ 2 := (Complex.re_le_norm _).trans (by rw [norm_pow]; gcongr)
  have h3 : ((r : ℂ) ^ 2).re = r ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Complex.sub_re, Complex.sub_re, h3]
  nlinarith

/-- Holomorphic and `≤ M` in the complex `d`-tube of the real sphere. -/
def Tube (F : (Fin 3 → ℂ) → ℂ) (r d M : ℝ) : Prop :=
  ∀ z : Fin 3 → ℂ, (∃ x : E3, ‖x‖ = r ∧ ‖z - fun i => (x i : ℂ)‖ < d) → DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ M

theorem Gc_tube {F : (Fin 3 → ℂ) → ℂ} {r d M ϱ : ℝ} (hT : Tube F r d M) {n e1 e2 : E3} (hF : Fr n e1 e2) (hr : 0 < r)
    (hϱ : 0 < ϱ) (hϱr : ϱ ≤ r / 4) (hϱd : 8 * ϱ ≤ d) :
    (∀ y : ℝ, |y| ≤ ϱ → DifferentiableOn ℂ (fun z => F (Zp n e1 e2 r z y)) (closedBall ((0 : ℝ) : ℂ) ϱ) ∧
      ∀ z ∈ closedBall ((0 : ℝ) : ℂ) ϱ, ‖F (Zp n e1 e2 r z y)‖ ≤ M) ∧
    (∀ x : ℝ, |x| ≤ ϱ → DifferentiableOn ℂ (fun w => F (Zp n e1 e2 r x w)) (closedBall ((0 : ℝ) : ℂ) ϱ) ∧
      ∀ w ∈ closedBall ((0 : ℝ) : ℂ) ϱ, ‖F (Zp n e1 e2 r x w)‖ ≤ M) := by
  have hn1 : ‖n‖ = 1 := by rw [norm_eq_sqrt_real_inner, hF.nn, Real.sqrt_one]
  have hrn : ‖r • n‖ = r := by
    rw [norm_smul, hn1, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have key : ∀ z y : ℂ, ‖z‖ ≤ ϱ → ‖y‖ ≤ ϱ → DifferentiableAt ℂ F (Zp n e1 e2 r z y) ∧ ‖F (Zp n e1 e2 r z y)‖ ≤ M :=
    fun z y hz hy => hT _ ⟨r • n, hrn, Zp_near hF hr hϱ hϱr hϱd hz hy⟩
  constructor
  · intro y hy
    have hy' : ‖(y : ℂ)‖ ≤ ϱ := by rw [Complex.norm_real]; exact hy
    refine ⟨fun z hz => DifferentiableAt.differentiableWithinAt ?_, fun z hz => (key z y (by simpa using hz) hy').2⟩
    have hz' : ‖z‖ ≤ ϱ := by simpa using hz
    refine DifferentiableAt.comp z (key z y hz' hy').1 (differentiableAt_pi.mpr fun i => ?_)
    have h1 : DifferentiableAt ℂ (fun z : ℂ => csq2 r z y) z := by
      unfold csq2
      exact DifferentiableAt.cpow_const (by fun_prop) (csq2_slit hr hϱr hz' hy')
    exact ((differentiableAt_id.mul_const _).add_const _).add (h1.mul_const _)
  · intro x hx
    have hx' : ‖(x : ℂ)‖ ≤ ϱ := by rw [Complex.norm_real]; exact hx
    refine ⟨fun z hz => DifferentiableAt.differentiableWithinAt ?_, fun z hz => (key x z hx' (by simpa using hz)).2⟩
    have hz' : ‖z‖ ≤ ϱ := by simpa using hz
    refine DifferentiableAt.comp z (key x z hx' hz').1 (differentiableAt_pi.mpr fun i => ?_)
    have h1 : DifferentiableAt ℂ (fun w : ℂ => csq2 r x w) z := by
      unfold csq2
      exact DifferentiableAt.cpow_const (by fun_prop) (csq2_slit hr hϱr hx' hz')
    exact ((differentiableAt_id.mul_const _).const_add _).add (h1.mul_const _)

/-- For real parameters this equals the point of the projection chart. -/
theorem Zp_real {n e1 e2 : E3} {r x y : ℝ} (h : 0 ≤ r ^ 2 - x ^ 2 - y ^ 2) :
    Zp n e1 e2 r x y = fun i => ((projChart (r • n) e1 e2 n r (x, y) i : ℝ) : ℂ) := by
  funext i
  rw [Zp, csq2_real h]
  simp only [projChart, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast; ring

theorem chart_norm {n e1 e2 : E3} (hF : Fr n e1 e2) {r x y : ℝ} (hr : 0 < r) (h : 0 ≤ r ^ 2 - x ^ 2 - y ^ 2) :
    ‖projChart (r • n) e1 e2 n r (x, y)‖ = r := by
  have e : projChart (r • n) e1 e2 n r (x, y) = x • e1 + y • e2 + Real.sqrt (r ^ 2 - x ^ 2 - y ^ 2) • n := by
    simp only [projChart, sub_smul]; abel
  have h1 := Real.mul_self_sqrt h
  have h2 : ⟪projChart (r • n) e1 e2 n r (x, y), projChart (r • n) e1 e2 n r (x, y)⟫ = r ^ 2 := by
    rw [e]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hF.h11, hF.h22, hF.nn, hF.n1, hF.n2,
      hF.h12, real_inner_comm n e1, real_inner_comm n e2, real_inner_comm e1 e2]
    nlinarith
  rw [norm_eq_sqrt_real_inner, h2, Real.sqrt_sq hr.le]

/-- A point of the sphere near the center is recovered from its projection coordinates. -/
theorem chart_inv {n e1 e2 : E3} (hF : Fr n e1 e2) {r : ℝ} (hr : 0 < r) {w : E3} (hw : ‖w‖ = r) (hd : dist w (r • n) ≤ r / 2) :
    w = projChart (r • n) e1 e2 n r (projInv (r • n) e1 e2 w) ∧
      (projInv (r • n) e1 e2 w).1 ^ 2 + (projInv (r • n) e1 e2 w).2 ^ 2 ≤ r ^ 2 := by
  have g1 : ‖e1‖ = 1 := by rw [norm_eq_sqrt_real_inner, hF.h11, Real.sqrt_one]
  have g2 : ‖e2‖ = 1 := by rw [norm_eq_sqrt_real_inner, hF.h22, Real.sqrt_one]
  have g3 : ‖n‖ = 1 := by rw [norm_eq_sqrt_real_inner, hF.nn, Real.sqrt_one]
  have on : Orthonormal ℝ ![e1, e2, n] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [g1, g2, g3, hF.n1, hF.n2, hF.h12, real_inner_comm n e1, real_inner_comm n e2,
      real_inner_comm e1 e2]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![e1, e2, n]) := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![e1, e2, n])) = 3 := by
      rw [finrank_span_eq_card on.linearIndependent]; simp
    rw [Submodule.eq_top_of_finrank_eq (h1.trans (by simp))]
  let bb := OrthonormalBasis.mk on hsp
  have hexp : w = ⟪e1, w⟫ • e1 + ⟪e2, w⟫ • e2 + ⟪n, w⟫ • n := by
    have h1 := bb.sum_repr w
    rw [Fin.sum_univ_three] at h1
    simp only [bb, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk] at h1
    exact h1.symm
  have hp1 : (projInv (r • n) e1 e2 w).1 = ⟪e1, w⟫ := by
    simp only [projInv, inner_sub_left, real_inner_smul_left, hF.n1, mul_zero, sub_zero]; exact real_inner_comm _ _
  have hp2 : (projInv (r • n) e1 e2 w).2 = ⟪e2, w⟫ := by
    simp only [projInv, inner_sub_left, real_inner_smul_left, hF.n2, mul_zero, sub_zero]; exact real_inner_comm _ _
  have hsum : ⟪e1, w⟫ ^ 2 + ⟪e2, w⟫ ^ 2 + ⟪n, w⟫ ^ 2 = r ^ 2 := by
    have h1 : ⟪w, w⟫ = r ^ 2 := by rw [real_inner_self_eq_norm_sq, hw]
    rw [← h1]
    conv_rhs => rw [hexp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hF.h11, hF.h22, hF.nn, hF.n1, hF.n2,
      hF.h12, real_inner_comm n e1, real_inner_comm n e2, real_inner_comm e1 e2]
    ring
  have hpos : 0 ≤ ⟪n, w⟫ := by
    have h1 : |⟪n, w - r • n⟫| ≤ r / 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_eq_sqrt_real_inner n, hF.nn, Real.sqrt_one, one_mul, ← dist_eq_norm]; exact hd
    rw [inner_sub_right, real_inner_smul_right, hF.nn, mul_one] at h1
    have := (abs_le.mp h1).1; linarith
  constructor
  · have h3 : Real.sqrt (r ^ 2 - ⟪e1, w⟫ ^ 2 - ⟪e2, w⟫ ^ 2) = ⟪n, w⟫ := by
      rw [show r ^ 2 - ⟪e1, w⟫ ^ 2 - ⟪e2, w⟫ ^ 2 = ⟪n, w⟫ ^ 2 by linarith, Real.sqrt_sq hpos]
    simp only [projChart]
    erw [hp1, hp2, h3, sub_smul]
    nth_rewrite 1 [hexp]; abel
  · rw [hp1, hp2]; nlinarith [sq_nonneg ⟪n, w⟫]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.exists_frame3
#print axioms PaperVerify.IM8.Gc_tube
#print axioms PaperVerify.IM8.chart_inv
