import PaperVerify.IM8InCirc
import PaperVerify.IM8Rotation
import PaperVerify.IM8TrigPoly
import PaperVerify.IM8TubeStrip
import PaperVerify.IM8StFinal

/-!
# lem:inner, Steps 1–2: Fourier coefficients on great circles

* `four_trunc`: bounded holomorphic on the strip `|Im θ| < b′` and `2π`-periodic ⇒ truncated Fourier expansion
  with coefficients `≤ Λe^{-b|u|}`;
* `tp_four`: the coefficients of a trigonometric polynomial of degree `l` vanish for `|u| > l`;
* **`row_four`**: row `a` of `(I-VK_c)^{-1}H` along the great circle `θ ↦ r(cos θ n′ + sin θ e₁)`: the
  coefficients `c_a(u)` are polynomially bounded, are `≤ Ce^{-2σ|u|}` for `|u| > l_a`, and the truncation
  error is `≤ Ce^{-σM}`.
-/

open Complex MeasureTheory Set Metric Polynomial
open scoped Real

namespace PaperVerify.IM8

theorem hs_cg {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E] {f g : ι → E} {a : E} (h : ∀ n, f n = g n) : HasSum f a ↔ HasSum g a := by rw [funext h]

theorem td_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (p : MvPolynomial σ R) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono fun m hm => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm
    rw [MvPolynomial.mem_support_iff]
    exact fun h => hm (by rw [h, map_zero])

theorem gammaSum_tail {b : ℝ} (hb : 0 < b) (S : Finset ℤ) (M : ℕ) (hS : ∀ u ∈ S, (M : ℝ) ≤ |(u : ℝ)|) :
    ∑ u ∈ S, Real.exp (-b * |(u : ℝ)|) ≤ gammaSum (b / 2) * Real.exp (-(b / 2 * M)) := by
  have h2 : 0 < b / 2 := by positivity
  calc _ ≤ ∑ u ∈ S, Real.exp (-(b / 2 * |(u : ℝ)|)) * Real.exp (-(b / 2 * M)) := by
        refine Finset.sum_le_sum fun u hu => ?_
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have := hS u hu; nlinarith
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact gam_le h2 S

theorem four_trunc {D : ℂ → ℂ} {b b' Λ : ℝ} (hb : 0 < b) (hbb : b < b') (hD : DifferentiableOn ℂ D (hstrip b')) (hΛ : ∀ z ∈ hstrip b', ‖D z‖ ≤ Λ)
    (hper : ∀ z : ℂ, D (z + 2 * π) = D z) : ∃ c : ℤ → ℂ, (∀ u, ‖c u‖ ≤ Λ * Real.exp (-b * |(u : ℝ)|)) ∧
      ∀ (M : ℕ) (θ : ℝ), ‖D θ - ∑ u ∈ Finset.Icc (-(M : ℤ)) M, c u * exp (I * u * θ)‖ ≤ Λ * (gammaSum (b / 2) * Real.exp (-(b / 2 * M))) := by
  haveI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  have hb'0 : 0 < b' := hb.trans hbb
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0 (by simpa using ofReal_mem_hstrip hb'0 0))
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℂ, d = fun x : ℝ => D x := ⟨_, rfl⟩
  have hdc : Continuous d := by rw [hd]; exact hD.continuousOn.comp_continuous continuous_ofReal fun x => ofReal_mem_hstrip hb'0 x
  have hdp : ∀ x : ℝ, d (x + 2 * π) = d x := fun x => by rw [hd]; have := hper x; push_cast; exact this
  have hd02 : d 0 = d (0 + 2 * π) := (hdp 0).symm
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, c = AddCircle.fourierCoeff (liftPer d hd02 hdc) := ⟨_, rfl⟩
  have hbound : ∀ n : ℤ, ‖c n‖ ≤ Λ * Real.exp (-b * |(n : ℝ)|) := fun n => by
    rw [hc, coeff_eq hd02 hdc n, hd]; exact coeff_bound hb hbb hD hΛ (fun z _ => hper z) n
  refine ⟨c, hbound, fun M θ => ?_⟩
  have hgs : Summable fun n : ℤ => Λ * Real.exp (-b * |(n : ℝ)|) := (gamma_summable hb).mul_left Λ
  have hcs : Summable c := Summable.of_norm_bounded hgs hbound
  -- pointwise expansion
  have hall : ∀ x : ℝ, x ∈ Icc (0 : ℝ) (2 * π) → HasSum (fun n : ℤ => c n * exp (I * n * x)) (d x) := by
    intro x hx
    have h1 := AddCircle.hasSum_fourier_series_apply_of_summable (f := liftPer d hd02 hdc) (by rw [← hc]; exact hcs) (x : AddCircle (2 * π))
    rw [liftPer_apply hd02 hdc hx, ← hc] at h1
    refine (hs_cg fun n => ?_).mp h1
    have h2 := fourier_neg_coe (-n) x
    rw [neg_neg] at h2
    rw [smul_eq_mul, h2]; congr 2; push_cast; ring
  have hallr : HasSum (fun n : ℤ => c n * exp (I * n * θ)) (d θ) := by
    obtain ⟨x, hx, k, hk⟩ : ∃ x ∈ Icc (0 : ℝ) (2 * π), ∃ k : ℤ, θ = x + k * (2 * π) := by
      refine ⟨toIcoMod Real.two_pi_pos 0 θ, ?_, toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
      · have := toIcoMod_mem_Ico Real.two_pi_pos 0 θ; rw [zero_add] at this; exact ⟨this.1, this.2.le⟩
      · have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ; rw [zsmul_eq_mul] at this; exact this.symm
    have hdk : d θ = d x := by
      have : Function.Periodic d (2 * π) := hdp
      rw [hk]; exact (this.int_mul k) x
    rw [hdk]
    refine (hs_cg fun n => ?_).mpr (hall x hx)
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨n * k, by rw [hk]; push_cast; ring⟩
  have hDd : D θ = d θ := by rw [hd]
  rw [hDd]
  obtain ⟨S, hS⟩ : ∃ S : Finset ℤ, S = Finset.Icc (-(M : ℤ)) M := ⟨_, rfl⟩
  rw [← hS]
  have hlim : Filter.Tendsto (fun T : Finset ℤ => ‖(∑ u ∈ T, c u * exp (I * u * θ)) - ∑ u ∈ S, c u * exp (I * u * θ)‖) Filter.atTop
      (nhds ‖d θ - ∑ u ∈ S, c u * exp (I * u * θ)‖) := (Filter.Tendsto.sub_const hallr _).norm
  refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨S, fun T hT => ?_⟩)
  rw [← Finset.sum_sdiff hT, add_sub_cancel_right]
  calc _ ≤ ∑ u ∈ T \ S, Λ * Real.exp (-b * |(u : ℝ)|) := by
        refine norm_sum_le_of_le _ fun u _ => ?_
        have h1 : ‖exp (I * u * θ)‖ = 1 := by
          rw [show I * (u : ℂ) * θ = ((u * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, h1, mul_one]; exact hbound u
    _ ≤ _ := by
        rw [← Finset.mul_sum]; gcongr
        refine gammaSum_tail hb _ M fun u hu => ?_
        have h1 := (Finset.mem_sdiff.mp hu).2
        rw [hS, Finset.mem_Icc] at h1
        have h2 : (M : ℤ) ≤ |u| := by by_contra h; push_neg at h; rw [abs_lt] at h; exact h1 ⟨h.1.le, h.2.le⟩
        exact_mod_cast h2

theorem tp_four {l : ℕ} {g : ℂ → ℂ} (hg : TP l g) {S : ℝ} (hS : ∀ x : ℝ, ‖g x‖ ≤ S) : ∃ c : ℤ → ℂ, (∀ u, ‖c u‖ ≤ S) ∧ (∀ u : ℤ, (l : ℤ) < |u| → c u = 0) ∧
    ∀ M : ℕ, l ≤ M → ∀ θ : ℝ, g θ = ∑ u ∈ Finset.Icc (-(M : ℤ)) M, c u * exp (I * u * θ) := by
  obtain ⟨p, hp, hpg⟩ := hg
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hn : ∀ (θ : ℝ) (m : ℕ), ‖exp (I * m * θ)‖ = 1 := fun θ m => by
    rw [show I * (m : ℂ) * θ = ((m * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hco : ∀ k : ℕ, ‖p.coeff k‖ ≤ S := by
    intro k
    have := coeff_circle p one_pos (B := S) (fun x hx => by
      obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, x = exp (I * θ) := ⟨x.arg, by
        have := Complex.norm_mul_exp_arg_mul_I x; rw [hx] at this; rw [mul_comm I]; simpa using this.symm⟩
      rw [hθ, hpg, norm_mul, hn, one_mul]; exact hS θ) k
    rwa [one_pow, mul_one] at this
  refine ⟨fun u => if |u| ≤ l then p.coeff (u + l).toNat else 0, fun u => ?_, fun u hu => ite_eq_right (not_le.mpr hu), fun M hM θ => ?_⟩
  · dsimp only; split_ifs
    · exact hco _
    · rw [norm_zero]; exact hS0
  · have h1 : g θ = exp (-(I * l * θ)) * p.eval (exp (I * θ)) := by rw [hpg, ← mul_assoc, ← Complex.exp_add]; simp
    rw [h1, eval_eq_sum_range' (by omega : p.natDegree < 2 * l + 1), Finset.mul_sum]
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun k : ℕ => (k : ℤ) - l) (fun u => (u + l).toNat) (fun k hk => ?_) (fun u hu => ?_) (fun k hk => ?_) (fun u hu => ?_) (fun k hk => ?_)
    · have := Finset.mem_range.mp hk
      rw [Finset.mem_filter, Finset.mem_Icc, abs_le]; refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · have := (Finset.mem_filter.mp hu).2; rw [abs_le] at this; rw [Finset.mem_range]; omega
    · show ((k : ℤ) - l + l).toNat = k; omega
    · have := (Finset.mem_filter.mp hu).2; rw [abs_le] at this
      show (((u + l).toNat : ℕ) : ℤ) - l = u; omega
    · have h2 : ((k : ℤ) - l + l).toNat = k := by omega
      rw [h2, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

namespace FM
variable {F : FM}

theorem Ut_real' {n l0 : ℕ} {K Kb : XR F.R →L[ℂ] XR F.R} (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKr : ∀ f, K (star f) = star (K f)) (a : WI n) (z : E3) :
    (F.TT n (l0 := l0) K Kb z (Sum.inl a) : ℂ) = F.Ut n K a z := by
  have h1 : star (K (F.Uc n K a)) = K (F.Uc n K a) := by rw [← hKr, Uc_star hK hKr]
  have h2 := pair_real (Vz_star F.k F.R z) h1
  have h3 : (F.TT n (l0 := l0) K Kb z (Sum.inl a)) = (F.Ut n K a z).re := rfl
  rw [h3, Ut0_eq, Complex.add_re, Complex.ofReal_re, Complex.ofReal_add, h2]

/-- Great circle. -/
theorem gc_sq {a b : Fin 3 → ℝ} (h1 : ∑ i, a i * a i = 1) (h2 : ∑ i, b i * b i = 1) (h3 : ∑ i, a i * b i = 0) (r : ℝ) (θ : ℂ) :
    ∑ i, gc a b r θ i * gc a b r θ i = (r : ℂ) ^ 2 := by
  have e : ∀ i, gc a b r θ i * gc a b r θ i = (r : ℂ) ^ 2 * (Complex.cos θ ^ 2 * ((a i * a i : ℝ) : ℂ) + Complex.sin θ ^ 2 * ((b i * b i : ℝ) : ℂ) + 2 * Complex.cos θ * Complex.sin θ * ((a i * b i : ℝ) : ℂ)) :=
    fun i => by rw [gc]; push_cast; ring
  simp_rw [e]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    ← Complex.ofReal_sum, h1, h2, h3]
  have := Complex.cos_sq_add_sin_sq θ
  push_cast; rw [mul_one, mul_one, mul_zero, add_zero, this, mul_one]

theorem gc_real' (n' e1 : E3) (r θ : ℝ) : gc (fun i => n' i) (fun i => e1 i) r θ = embC (r • (Real.cos θ • n' + Real.sin θ • e1)) := gc_real n' e1 r θ

set_option maxHeartbeats 1000000 in
theorem row_four (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) : ∃ σ C : ℝ, 0 < σ ∧ σ ≤ 1 / 4 ∧ 0 ≤ C ∧ ∀ (n l0 : ℕ), 1 ≤ n → ∀ Kb : XR F.R →L[ℂ] XR F.R, KB F Kb →
    ∀ (r : ℝ) (n' e1 e2 : E3), F.R / 2 ≤ r → r ≤ F.R → Fr n' e1 e2 → ∀ a : WI n, ∃ c : ℤ → ℂ, (∀ u, ‖c u‖ ≤ C * (n : ℝ) ^ 2) ∧
      (∀ u : ℤ, ((a.1 : ℕ) : ℤ) < |u| → ‖c u‖ ≤ C * Real.exp (-(2 * σ * |(u : ℝ)|))) ∧
      ∀ θ : ℝ, ‖(F.TT n (l0 := l0) Kb Kb (r • (Real.cos θ • n' + Real.sin θ • e1)) (Sum.inl a) : ℂ) - ∑ u ∈ Finset.Icc (-(n : ℤ)) n, c u * exp (I * u * θ)‖ ≤
        C * Real.exp (-(σ * n)) := by
  classical
  have hR := F.hR
  obtain ⟨δ, CV, hδ, hδR, hCV, v1, v2, v3⟩ := VcC_hol F.k hR hbR
  obtain ⟨b', hb'⟩ : ∃ b', b' = min (δ / 16) 1 := ⟨_, rfl⟩
  have hb'0 : 0 < b' := by rw [hb']; positivity
  have hb'1 : b' ≤ 1 := by rw [hb']; exact min_le_right _ _
  have hb'δ : 16 * b' ≤ δ := by have : b' ≤ δ / 16 := by rw [hb']; exact min_le_left _ _
                                linarith
  have hCG := F.CG_pos
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = CV * (F.CG⁻¹) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hcR : 0 ≤ cRR F.R := Real.sqrt_nonneg _
  have hΓ := gammaSum_nonneg (b' / 2 / 2)
  refine ⟨b' / 4, 4 * cRR F.R + Λ + Λ * gammaSum (b' / 2 / 2), by positivity, by linarith, by positivity, fun n l0 hn Kb hKb r n' e1 e2 hr1 hr2 hFr a => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr0 : 0 < r := by linarith
  have hKh := hKb.half
  obtain ⟨g, hg⟩ : ∃ g, g = Kb (F.Uc n Kb a) := ⟨_, rfl⟩
  have hgs : SupB F.b F.R g := by rw [hg]; exact hKb.sup _
  have hgn : ‖g‖ ≤ F.CG⁻¹ := by
    rw [hg]
    calc _ ≤ ‖Kb‖ * ‖F.Uc n Kb a‖ := Kb.le_opNorm _
      _ ≤ (2 * F.CG)⁻¹ * 2 := by have := K_le hKh; have := Uc_norm hKh a; gcongr
      _ = _ := by field_simp
  have nrm : ∀ {v : E3}, inner ℝ v v = (1 : ℝ) → ‖v‖ = 1 := fun {v} h => by
    rw [real_inner_self_eq_norm_sq] at h; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  have hvn : ‖n'‖ = 1 := nrm hFr.nn
  have hve : ‖e1‖ = 1 := nrm hFr.h11
  have hdot : ∀ v w : E3, inner ℝ v w = ∑ i, v i * w i := fun v w => by rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hS : ∀ θ : ℝ, r • (Real.cos θ • n' + Real.sin θ • e1) ∈ Sc F.R := fun θ => by
    have := gc_norm hFr hr0 θ; exact ⟨by rw [this]; exact hr1, by rw [this]; exact hr2⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ → Fin 3 → ℂ, γ = gc (fun i => n' i) (fun i => e1 i) r := ⟨_, rfl⟩
  have hγr : ∀ θ : ℝ, γ θ = embC (r • (Real.cos θ • n' + Real.sin θ • e1)) := fun θ => by rw [hγ]; exact gc_real' n' e1 r θ
  have hγp : ∀ θ : ℂ, γ (θ + 2 * π) = γ θ := fun θ => by rw [hγ]; funext i; rw [gc, gc, Complex.cos_add_two_pi, Complex.sin_add_two_pi]
  -- regular wave part
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℂ → ℂ, g1 = fun θ => hcC F.k F.R a (γ θ) := ⟨_, rfl⟩
  have hTP : TP a.1 g1 := by
    have h1 : TP a.1 fun θ => MvPolynomial.eval (fun i => γ θ i) (MvPolynomial.map Complex.ofRealHom (phP a.1 a.2)) := by
      refine TP_eval _ ((td_map_le _ _).trans (phP_hom a.1 a.2).totalDegree_le) (fun i θ => γ θ i) fun i => ?_
      refine TP_congr (fun θ => ?_) (TP_smul (r : ℂ) (TP_add (TP_smul (n' i : ℂ) TP_cos) (TP_smul (e1 i : ℂ) TP_sin)))
      rw [hγ, gc]; ring
    refine TP_congr (fun θ => ?_) (TP_smul ((((Real.sqrt (alSq a.1 F.k F.R))⁻¹ : ℝ) : ℂ) * gRad a.1 F.k ((r : ℂ) ^ 2)) h1)
    rw [hg1]; simp only [hcC]
    have : ∑ i, γ θ i * γ θ i = (r : ℂ) ^ 2 := by
      rw [hγ]
      exact gc_sq (by rw [← hdot]; exact hFr.nn) (by rw [← hdot]; exact hFr.h11) (by rw [← hdot]; exact hFr.n1) r θ
    rw [this]; ring
  have hg1r : ∀ θ : ℝ, g1 θ = (hx F.k F.R a (r • (Real.cos θ • n' + Real.sin θ • e1)) : ℂ) := fun θ => by
    rw [hg1]; (try simp only []); rw [hγr]; exact hcC_real F.k F.R a (r • (Real.cos θ • n' + Real.sin θ • e1))
  have hg1b : ∀ θ : ℝ, ‖g1 θ‖ ≤ 4 * cRR F.R * (n : ℝ) ^ 2 := fun θ => by
    rw [hg1r, Complex.norm_real]
    have hne : r • (Real.cos θ • n' + Real.sin θ • e1) ≠ 0 := by rw [← norm_pos_iff, gc_norm hFr hr0]; exact hr0
    refine (hx_sup F.hk hR F.hkR a hne (hS θ).2).trans ?_
    calc cRR F.R * ((n : ℝ) + 1) ^ 2 ≤ cRR F.R * (2 * (n : ℝ)) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  obtain ⟨d1, hd1, hd1z, hd1s⟩ := tp_four hTP hg1b
  -- core correction part
  obtain ⟨g2, hg2⟩ : ∃ g2 : ℂ → ℂ, g2 = fun θ => pair (muR F.R) (VcC F.k F.b F.R (γ θ)) g := ⟨_, rfl⟩
  have hmem : ∀ θ ∈ hstrip b', γ θ ∈ Eeta (Sc F.R) δ := by
    intro θ hθ
    have hθ' : |θ.im| < b' := hθ
    simp only [Eeta, mem_iUnion, mem_ball, dist_eq_norm]
    refine ⟨_, hS θ.re, ?_⟩
    rw [← hγr, hγ]
    refine (gc_dev _ _ r θ).trans_lt ?_
    have hv1 : ‖(fun i => n' i : Fin 3 → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (PiLp.norm_apply_le n' i).trans hvn.le
    have hv2 : ‖(fun i => e1 i : Fin 3 → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (PiLp.norm_apply_le e1 i).trans hve.le
    have hexp : Real.exp |θ.im| - 1 ≤ 2 * |θ.im| := by
      have h1 := Real.abs_exp_sub_one_le (x := |θ.im|) (by rw [abs_abs]; linarith)
      rw [abs_abs] at h1; exact (le_abs_self _).trans h1
    have h0 := abs_nonneg θ.im
    have h1 : |r| ≤ 1 := by rw [abs_of_pos hr0]; linarith
    have h2 : 0 ≤ Real.exp |θ.im| - 1 := by have := Real.add_one_le_exp |θ.im|; linarith
    calc _ ≤ 1 * (1 + 1) * (2 * |θ.im|) := by gcongr
      _ < δ := by linarith
  have hγd : Differentiable ℂ γ := by rw [hγ]; exact gc_differentiable _ _ r
  have hD2 : DifferentiableOn ℂ g2 (hstrip b') := by
    have h1 : DifferentiableOn ℂ (fun θ => VcC F.k F.b F.R (γ θ)) (hstrip b') := v1.comp hγd.differentiableOn hmem
    have h2 : g2 = fun θ => ((pair (muR F.R)).flip g) (VcC F.k F.b F.R (γ θ)) := by rw [hg2]; rfl
    rw [h2]
    exact ((pair (muR F.R)).flip g).differentiable.comp_differentiableOn h1
  have hB2 : ∀ θ ∈ hstrip b', ‖g2 θ‖ ≤ Λ := fun θ hθ => by
    rw [hg2, hΛ]
    exact (pair_le _ _ _).trans (mul_le_mul (v2 _ (hmem θ hθ)) hgn (norm_nonneg _) hCV)
  obtain ⟨d2, hd2, hd2s⟩ := four_trunc (b := b' / 2) (by positivity) (by linarith) hD2 hB2 (fun θ => by rw [hg2]; simp only [hγp])
  refine ⟨fun u => d1 u + d2 u, fun u => ?_, fun u hu => ?_, fun θ => ?_⟩
  · refine (norm_add_le _ _).trans ?_
    have h1 : Λ * Real.exp (-(b' / 2) * |(u : ℝ)|) ≤ Λ * 1 := by
      gcongr; rw [Real.exp_le_one_iff]; have : 0 ≤ b' / 2 * |(u : ℝ)| := by positivity
      linarith
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    have h2 : 0 ≤ Λ * gammaSum (b' / 2 / 2) := by positivity
    have := hd1 u; have := hd2 u
    nlinarith
  · dsimp only
    rw [hd1z u hu, zero_add]
    refine (hd2 u).trans ?_
    have e : -(b' / 2) * |(u : ℝ)| = -(2 * (b' / 4) * |(u : ℝ)|) := by ring
    rw [e]; gcongr
    have : 0 ≤ Λ * gammaSum (b' / 2 / 2) := by positivity
    linarith
  · have h1 : (F.TT n (l0 := l0) Kb Kb (r • (Real.cos θ • n' + Real.sin θ • e1)) (Sum.inl a) : ℂ) = g1 θ + g2 θ := by
      rw [Ut_real' hKh hKb.real a, Ut0_eq, hg1r, hg2, ← hg]
      (try simp only [])
      rw [hγr, v3 _ (hS θ) g hgs]
    have h2 := hd1s n (by have := a.1.2; omega) θ
    have h3 := hd2s n θ
    rw [h1, h2]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [add_sub_add_left_eq_sub]
    refine h3.trans ?_
    have e : Real.exp (-(b' / 2 / 2 * n)) = Real.exp (-(b' / 4 * n)) := by congr 1; ring
    rw [e, ← mul_assoc]
    refine le_add_of_nonneg_left ?_
    have hex := Real.exp_pos (-(b' / 4 * (n : ℝ)))
    first
      | positivity
      | (have hc0 : 0 ≤ cRR F.R := by positivity
         have hl0 : 0 ≤ Λ := by assumption
         positivity)

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.four_trunc
#print axioms PaperVerify.IM8.FM.row_four
