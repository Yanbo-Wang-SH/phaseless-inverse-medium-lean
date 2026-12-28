import PaperVerify.IM8BnHol
import PaperVerify.IM8PhaseFull

/-!
# Holomorphic pullback of `Ṁ` (off the diagonal)

`Ṁ[v](x,y) = Re(e^{-ik|x−y|} Ẇ[v](x,y))`. Off the diagonal `|x − y|` is the restriction of `csq^{1/2}`,
so `e^{-ik|x−y|}Ẇ` is holomorphic on a product of two charts, `Ṁ` is its real part (`reE`), and `Ṁ²` also
extends holomorphically.

* `Setup.Mfun`: `Ṁ[q₁−q₂]` on `Γ²`;
* `Setup.Wd_pullW`: the pullback of `Ẇ` itself (used in the chord argument of step 1);
* `Setup.M_pull`: the pullback of `Ṁ²` (`p₁ ≠ p₂`).
-/

open MeasureTheory Metric Set Filter
open scoped Real ENNReal Topology BoundedContinuousFunction ComplexConjugate

namespace PaperVerify.IM8

/-- Complex extension of `e^{-ik|x−y|}`. -/
noncomputable def Ec (k : ℝ) (e : (Fin 3 → ℂ) × (Fin 3 → ℂ)) : ℂ :=
  Complex.exp (-(Complex.I * k * (csq e.1 e.2) ^ (((1 / 2 : ℝ)) : ℂ)))

theorem Ec_real (k : ℝ) (x y : E3) :
    Ec k (embC x, embC y) = Complex.exp (-(Complex.I * k * (‖x - y‖ : ℂ))) := by
  show Complex.exp (-(Complex.I * k * (csq (embC x) (embC y)) ^ (((1 / 2 : ℝ)) : ℂ))) = _
  rw [csq_embC2, ← Complex.ofReal_cpow (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

theorem Ec_diff (k : ℝ) {e : (Fin 3 → ℂ) × (Fin 3 → ℂ)} (hre : 0 < (csq e.1 e.2).re) :
    DifferentiableAt ℂ (Ec k) e := by
  have hc : DifferentiableAt ℂ (fun e : (Fin 3 → ℂ) × (Fin 3 → ℂ) => csq e.1 e.2) e := by
    unfold csq; fun_prop
  have h1 := hc.cpow_const (c := (((1 / 2 : ℝ)) : ℂ)) (Complex.mem_slitPlane_iff.mpr (Or.inl hre))
  exact ((h1.const_mul (Complex.I * k)).neg).cexp

namespace Setup
variable (S : Setup)

/-- `Ṁ[q₁−q₂]` on `Γ²`. -/
noncomputable def Mfun (a b : S.KK) (x : S.Γ × S.Γ) : ℝ :=
  (Complex.exp (-(Complex.I * S.k * (‖(x.1 : E3) - x.2‖ : ℂ))) * S.Wd (a.1 - b.1) (embC x.1) (embC x.2)).re

theorem Mfun_cont (a b : S.KK) : Continuous (S.Mfun a b) := by
  unfold Mfun
  refine Complex.continuous_re.comp (Continuous.mul ?_ (S.WdΓ_cont _))
  refine (Continuous.neg (continuous_const.mul ?_)).cexp
  exact Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd)).norm

/-- Pullback of `Ẇ`. -/
theorem Wd_pullW {p1 p2 : E3} (c1 : SurfChart S.Γ p1) (c2 : SurfChart S.Γ p2) (h1 : p1 ∈ S.Γ)
    (h2 : p2 ∈ S.Γ) :
    ∃ r > 0, r ≤ c1.r ∧ r ≤ c2.r ∧ ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ a b : S.KK,
      DifferentiableOn ℂ (fun z => S.Wd (a.1 - b.1) (chi2 c1 c2 z).1 (chi2 c1 c2 z).2) (ball 0 r) ∧
      ∀ z ∈ ball (0 : Fin 4 → ℂ) r, ‖S.Wd (a.1 - b.1) (chi2 c1 c2 z).1 (chi2 c1 c2 z).2‖ ≤ Λ := by
  obtain ⟨η, hη, Λ0, hΛ0, h⟩ := S.ana_d
  obtain ⟨M, hM, hMb⟩ := S.KK_bdd
  have hN : Eeta S.Γ η ×ˢ Eeta S.Γ η ∈ 𝓝 (embC p1, embC p2) :=
    ((Eeta_open S.Γ η).prod (Eeta_open S.Γ η)).mem_nhds ⟨S.mem_E hη h1, S.mem_E hη h2⟩
  obtain ⟨r, hr, r1, r2, hm, hd⟩ := pull c1 c2 hN
    (F := fun ab : S.KK × S.KK => fun e => S.Wd (ab.1.1 - ab.2.1) e.1 e.2) fun ab => (h _).1
  refine ⟨r, hr, r1, r2, Λ0 * (2 * M), by positivity, fun a b => ⟨hd (a, b), fun z hz => ?_⟩⟩
  refine ((h (a.1 - b.1)).2 (chi2 c1 c2 z) (hm z hz)).trans (mul_le_mul_of_nonneg_left ?_ hΛ0)
  calc ‖a.1 - b.1‖ ≤ ‖a.1‖ + ‖b.1‖ := norm_sub_le _ _
    _ ≤ 2 * M := by linarith [hMb a, hMb b]

/-- **Holomorphic pullback of `Ṁ²`** (off the diagonal). -/
theorem M_pull {p1 p2 : E3} (c1 : SurfChart S.Γ p1) (c2 : SurfChart S.Γ p2) (h1 : p1 ∈ S.Γ)
    (h2 : p2 ∈ S.Γ) (hne : p1 ≠ p2) :
    ∃ r > 0, r ≤ c1.r ∧ r ≤ c2.r ∧ ∃ Λ : ℝ, 0 < Λ ∧ ∃ f : S.KK → S.KK → (Fin 4 → ℂ) → ℂ,
      (∀ a b, DifferentiableOn ℂ (f a b) (ball 0 r)) ∧
      (∀ a b, ∀ z ∈ ball (0 : Fin 4 → ℂ) r, ‖f a b z‖ ≤ Λ) ∧
      (∀ a b, ∀ u ∈ ball (0 : Fin 4 → ℝ) r,
        ‖f a b (cpx u)‖ = |S.Mfun a b (psi c1 c2 h1 h2 u) ^ 2|) := by
  obtain ⟨η, hη, Λ0, hΛ0, h⟩ := S.ana_d
  obtain ⟨M, hM, hMb⟩ := S.KK_bdd
  set e0 : (Fin 3 → ℂ) × (Fin 3 → ℂ) := (embC p1, embC p2)
  have hpos : 0 < (csq e0.1 e0.2).re := by
    simp only [e0]
    rw [csq_embC2, Complex.ofReal_re]
    have := norm_pos_iff.mpr (sub_ne_zero.mpr hne); positivity
  have hcont : Continuous fun e : (Fin 3 → ℂ) × (Fin 3 → ℂ) => (csq e.1 e.2).re := by
    unfold csq; fun_prop
  have hN1 : ∀ᶠ e : (Fin 3 → ℂ) × (Fin 3 → ℂ) in 𝓝 e0, 0 < (csq e.1 e.2).re :=
    hcont.continuousAt.eventually (lt_mem_nhds hpos)
  have hN2 : ∀ᶠ e : (Fin 3 → ℂ) × (Fin 3 → ℂ) in 𝓝 e0, ‖Ec S.k e‖ < ‖Ec S.k e0‖ + 1 :=
    (Ec_diff S.k hpos).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hN3 : ∀ᶠ e : (Fin 3 → ℂ) × (Fin 3 → ℂ) in 𝓝 e0, e ∈ Eeta S.Γ η ×ˢ Eeta S.Γ η :=
    ((Eeta_open S.Γ η).prod (Eeta_open S.Γ η)).mem_nhds ⟨S.mem_E hη h1, S.mem_E hη h2⟩
  obtain ⟨r, hr, r1, r2, hm, hd⟩ := pull c1 c2 ((hN1.and hN2).and hN3)
    (F := fun ab : S.KK × S.KK => fun e => Ec S.k e * S.Wd (ab.1.1 - ab.2.1) e.1 e.2)
    fun ab e he => (Ec_diff S.k he.1.1).differentiableWithinAt.mul
      (((h _).1 e he.2).mono fun e' he' => he'.2)
  set B0 := (‖Ec S.k e0‖ + 1) * (Λ0 * (2 * M))
  have hB0 : 0 ≤ B0 := by positivity
  set g : S.KK → S.KK → (Fin 4 → ℂ) → ℂ := fun a b z =>
    Ec S.k (chi2 c1 c2 z) * S.Wd (a.1 - b.1) (chi2 c1 c2 z).1 (chi2 c1 c2 z).2
  have gd : ∀ a b, DifferentiableOn ℂ (g a b) (ball 0 r) := fun a b => hd (a, b)
  have gb : ∀ a b, ∀ z ∈ ball (0 : Fin 4 → ℂ) r, ‖g a b z‖ ≤ B0 := fun a b z hz => by
    have hz' := hm z hz
    show ‖Ec S.k (chi2 c1 c2 z) * S.Wd (a.1 - b.1) (chi2 c1 c2 z).1 (chi2 c1 c2 z).2‖ ≤
      (‖Ec S.k e0‖ + 1) * (Λ0 * (2 * M))
    rw [norm_mul]
    refine mul_le_mul hz'.1.2.le ((h (a.1 - b.1)).2 (chi2 c1 c2 z) hz'.2 |>.trans
      (mul_le_mul_of_nonneg_left ?_ hΛ0)) (norm_nonneg _) (by positivity)
    calc ‖a.1 - b.1‖ ≤ ‖a.1‖ + ‖b.1‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hMb a, hMb b]
  have hre := fun a b => reim_props hr (gd a b) (gb a b)
  refine ⟨r, hr, r1, r2, B0 ^ 2 + 1, by positivity, fun a b z => reE (g a b) z ^ 2,
    fun a b => ((hre a b).1).pow 2, fun a b z hz => ?_, fun a b u hu => ?_⟩
  · show ‖reE (g a b) z ^ 2‖ ≤ _
    rw [norm_pow]
    have := ((hre a b).2.2.1 z hz).1
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith
  · show ‖reE (g a b) (cpx u) ^ 2‖ = _
    rw [((hre a b).2.2.2 u).1]
    have e1 : (g a b (cpx u)).re = S.Mfun a b (psi c1 c2 h1 h2 u) := by
      show (Ec S.k (chi2 c1 c2 (cpx u)) *
        S.Wd (a.1 - b.1) (chi2 c1 c2 (cpx u)).1 (chi2 c1 c2 (cpx u)).2).re = _
      rw [chi2_real c1 c2 h1 h2 hr r1 r2 hu, Ec_real]
      rfl
    rw [e1, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs]

end Setup

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.M_pull
