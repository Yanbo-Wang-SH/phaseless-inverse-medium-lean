import PaperVerify.IM8DcTail3

/-!
# The low rows of the first variation (the integrals in steerlem)

For `f ∈ ℋ` (supported in the outer annulus): `(y_j, fU_c) = ∫fΘ_jU_c + iΣ_a B_{aj}∫fU_aU_c`.
-/

open MeasureTheory Metric Set Matrix Filter Topology

namespace PaperVerify.IM8
namespace FM
variable {F : FM} {n l0 : ℕ} {K Kb : XR F.R →L[ℂ] XR F.R}

theorem Uc_ae (hK : F.CG * ‖K‖ ≤ 1 / 2) (a : WI n) : (F.Uc n K a : E3 → ℂ) =ᵐ[muR F.R] fun z => F.Ut n K a z := by
  have h := F.fld_ae n (fun _ => 0) (Pi.single a 1) (K (F.Uc n K a))
  rw [← Uc_eqG hK a] at h
  exact h

theorem yc_ae (hK : F.CG * ‖K‖ ≤ 1 / 2) (j : JJ n l0) : (F.yc n K Kb j : E3 → ℂ) =ᵐ[muR F.R] fun z => F.yt n K Kb j z := by
  have h := F.fld_ae n (F.iO n) 0 (K (F.yc n K Kb j) + F.Dj n Kb j)
  rw [← yc_eqG hK j] at h
  exact h

theorem Ut_real (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKr : ∀ f, K (star f) = star (K f)) (a : WI n) (z : E3) :
    (F.TT n (l0 := l0) K Kb z (Sum.inl a) : ℂ) = F.Ut n K a z := by
  have h1 : star (K (F.Uc n K a)) = K (F.Uc n K a) := by rw [← hKr, Uc_star hK hKr]
  have h2 := pair_real (Vz_star F.k F.R z) h1
  have h3 : (F.TT n (l0 := l0) K Kb z (Sum.inl a)) = (F.Ut n K a z).re := rfl
  rw [h3, Ut0_eq, Complex.add_re, Complex.ofReal_re, Complex.ofReal_add, h2]

/-- For `f` with outer support: `∫_{B_R} = ∫`. -/
theorem pair_mulS {s : ℝ} (hs : 3 / 2 < s) (hn : 8 ≤ n) (f : shell s (shA F.R n)) {p q : XR F.R} {P Q : E3 → ℂ} (hp : (p : E3 → ℂ) =ᵐ[muR F.R] P)
    (hq : (q : E3 → ℂ) =ᵐ[muR F.R] Q) : pair (muR F.R) p (mulS hs F.R _ f q) = ∫ z, ((iF f.1 z).re : ℂ) * (P z * Q z) := by
  have hR := F.hR
  have hreal : ∀ z, iF f.1 z = ((iF f.1 z).re : ℂ) := fun z => by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]; exact f.2.1 z
  have h1 : pair (muR F.R) p (mulS hs F.R _ f q) = ∫ z, ((iF f.1 z).re : ℂ) * (P z * Q z) ∂(muR F.R) := by
    rw [pair_apply]
    refine integral_congr_ae ?_
    filter_upwards [hp, hq, mulS_ae hs F.R _ f q] with z a1 a2 a3
    rw [a1, a3, a2, ← hreal]; ring
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  have h2 : iF f.1 z = 0 := by
    refine f.2.2 z fun hA => hz ?_
    rw [mem_ball_zero_iff]
    have h3 : |‖z‖ - F.R * (1 - 2 / n)| ≤ F.R / n := hA
    have h4 := (abs_le.mp h3).2
    have h5 : F.R * (1 - 2 / (n : ℝ)) + F.R / n = F.R - F.R / n := by ring
    have h6 : 0 < F.R / (n : ℝ) := by have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
                                      positivity
    linarith
  rw [h2, Complex.zero_re, Complex.ofReal_zero, zero_mul]

/-- **The low rows**. -/
theorem Q1_low {s : ℝ} (hs : 3 / 2 < s) (hn : 8 ≤ n) (hKb : KB F Kb) (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKr : ∀ f, K (star f) = star (K f))
    (hg : ∀ i j : WI n ⊕ JJ n l0, Bg F.R (gij K Kb i j)) (f : shell s (shA F.R n)) (j : JJ n l0) (c : WI n) :
    Q1 F n K Kb (mulS hs F.R _ f) j.1 c = (intD hs _ hg f (j, c) : ℂ) + Complex.I * ∑ a, (BB K Kb a j : ℂ) * (intW hs _ hg f (a, c) : ℂ) := by
  have hreal : ∀ i j' : WI n ⊕ JJ n l0, ∀ z, (iF f.1 z).re * gij K Kb i j' z = (iF f.1 z).re * (F.TT n K Kb z i * F.TT n K Kb z j') := by
    intro i j' z
    by_cases hz : z ∈ Sc F.R
    · rw [gij, ite_eq_left hz]
    · have h2 : iF f.1 z = 0 := f.2.2 z fun hA => hz (shA_sub F.hR hn hA)
      rw [h2, Complex.zero_re, zero_mul, zero_mul]
  have h1 : Q1 F n K Kb (mulS hs F.R _ f) j.1 c = ∫ z, ((iF f.1 z).re : ℂ) * (F.yt n K Kb j z * F.Ut n K c z) := by
    rw [Q1, Matrix.of_apply, yy_eq]
    exact pair_mulS hs hn f (yc_ae hK j) (Uc_ae hK c)
  have h2 : ∀ z, ((iF f.1 z).re : ℂ) * (F.yt n K Kb j z * F.Ut n K c z) =
      (((iF f.1 z).re * gij K Kb (Sum.inr j) (Sum.inl c : WI n ⊕ JJ n l0) z : ℝ) : ℂ) +
        ∑ a, Complex.I * (BB K Kb a j : ℂ) * (((iF f.1 z).re * gij K Kb (Sum.inl a) (Sum.inl c : WI n ⊕ JJ n l0) z : ℝ) : ℂ) := by
    intro z
    rw [yt_split hKb hK hKr j z, ← Ut_real (l0 := l0) (Kb := Kb) hK hKr c z, hreal]
    simp_rw [hreal]
    push_cast
    rw [add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    congr 1
    try ring
    try exact Finset.sum_congr rfl fun a _ => by ring
  have hi : ∀ i j' : WI n ⊕ JJ n l0, Integrable fun z => (((iF f.1 z).re * gij K Kb i j' z : ℝ) : ℂ) := fun i j' => (ell_int hs (hg i j') f).ofReal
  rw [h1]
  simp_rw [h2]
  rw [integral_add (hi _ _) (integrable_finsetSum _ fun a _ => (hi _ _).const_mul _), integral_finsetSum _ fun a _ => (hi _ _).const_mul _]
  simp_rw [integral_const_mul, integral_complex_ofReal]
  rw [← intD_apply hs _ hg f j c, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← intW_apply hs _ hg f a c]; ring

/-- Bounds for `Q1` and `Q2`. -/
theorem Q_bd (hK : F.CG * ‖K‖ ≤ 1 / 2) (hKb : F.CG * ‖Kb‖ ≤ 1 / 2) (D : XR F.R →L[ℂ] XR F.R) (a c : WI n) :
    ‖Q1 F n K Kb D a c‖ ≤ 8 * F.CG * ‖D‖ ∧ ‖Q2 F n K Kb D a c‖ ≤ 16 * F.CG ^ 2 * ‖D‖ ^ 2 := by
  have hCG := F.CG_nonneg
  have hy : ‖F.yy n K Kb a‖ ≤ 4 * F.CG := by
    have h1 := (ivO_spec (GK_half (n := n) hK)).2.2 (F.Gn n (F.Dd n Kb a))
    have h2 := (F.Gn n).le_of_opNorm_le (F.Gn_norm n) (F.Dd n Kb a)
    have h3 : F.CG * ‖F.Dd n Kb a‖ ≤ F.CG * 2 := by have := Dd_norm hKb (n := n) a; gcongr
    rw [yy]; linarith
  have hU := Uc_norm hK (n := n) c
  have h1 : ‖D (F.Uc n K c)‖ ≤ ‖D‖ * 2 := (D.le_opNorm _).trans (by gcongr)
  constructor
  · refine (pair_le _ _ _).trans ?_
    calc _ ≤ (4 * F.CG) * (‖D‖ * 2) := by gcongr
      _ = _ := by ring
  · refine (pair_le _ _ _).trans ?_
    have h2 : ‖F.RG n K (D (F.Uc n K c))‖ ≤ 2 * F.CG * (‖D‖ * 2) := ((F.RG n K).le_opNorm _).trans (by have := RG_norm (n := n) hK; gcongr)
    have h3 : ‖D (F.RG n K (D (F.Uc n K c)))‖ ≤ ‖D‖ * (2 * F.CG * (‖D‖ * 2)) := (D.le_opNorm _).trans (by gcongr)
    calc _ ≤ (4 * F.CG) * (‖D‖ * (2 * F.CG * (‖D‖ * 2))) := by gcongr
      _ = _ := by ring

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.Q1_low
#print axioms PaperVerify.IM8.FM.Q_bd
