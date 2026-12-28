import PaperVerify.IM8InGrid
import PaperVerify.IM8StData
import PaperVerify.IM8InFour
import PaperVerify.IM8InNum
import PaperVerify.IM8TraceSV
import PaperVerify.IM8SphArea

/-!
# lem:inner: assembly of Steps 1–4 (inner model)

* `bil_bd`, `k_bd`: (angular), `|k_{uv}| ≤ Ge^{-2σ min(|u|,|v|)}`;
* `tr_low`: the trace of `(I-VK_c)^{-1}H` on the sphere of radius `R(1-2/n)` is `≥ c` (`‖K_c‖` small);
* **`inner_core`**: `‖P̃‖ = 1`, smallness near the diagonal, decay of `P̃_{≥l,≥l}` ⇒ contradiction.
-/

open MeasureTheory Metric Set Matrix
open PaperVerify.IM3 PaperVerify.PDE

namespace PaperVerify.IM8

theorem bil_bd {d : Type*} [Fintype d] {P : Matrix d d ℝ} (hP : Pᵀ = P) (V : Submodule ℝ (d → ℝ)) {q : ℝ} (h : ∀ x ∈ V, |x ⬝ᵥ (P *ᵥ x)| ≤ q * (x ⬝ᵥ x)) {x y : d → ℝ} (hx : x ∈ V) (hy : y ∈ V) :
    |x ⬝ᵥ (P *ᵥ y)| ≤ q * ((x ⬝ᵥ x + y ⬝ᵥ y) / 2) := by
  have h1 := h _ (V.add_mem hx hy)
  have h2 := h _ (V.sub_mem hx hy)
  have hs : y ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ y) := by rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]
  have e1 : (x + y) ⬝ᵥ (P *ᵥ (x + y)) - (x - y) ⬝ᵥ (P *ᵥ (x - y)) = 4 * (x ⬝ᵥ (P *ᵥ y)) := by
    simp only [mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, hs]; ring
  have e2 : (x + y) ⬝ᵥ (x + y) + (x - y) ⬝ᵥ (x - y) = 2 * (x ⬝ᵥ x + y ⬝ᵥ y) := by
    simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]; ring
  have h3 := abs_sub ((x + y) ⬝ᵥ (P *ᵥ (x + y))) ((x - y) ⬝ᵥ (P *ᵥ (x - y)))
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h3
  have h4 : q * ((x + y) ⬝ᵥ (x + y)) + q * ((x - y) ⬝ᵥ (x - y)) = q * (2 * (x ⬝ᵥ x + y ⬝ᵥ y)) := by rw [← mul_add, e2]
  linarith

/-- (angular). -/
theorem k_bd {n : ℕ} (hn : 1 ≤ n) {P : Matrix (WI n) (WI n) ℝ} (hP : Pᵀ = P) (hP1 : ∀ a b, |P a b| ≤ 1) {G0 σ C : ℝ} (hG0 : 0 ≤ G0) (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 4) (hC : 0 ≤ C)
    (hdec : ∀ (l : ℕ) (x : WI n → ℝ), (∀ i, (i.1 : ℕ) < l → x i = 0) → |x ⬝ᵥ (P *ᵥ x)| ≤ G0 * (1 / 4) ^ l * (x ⬝ᵥ x))
    {c : WI n → ℤ → ℂ} (c1 : ∀ a u, ‖c a u‖ ≤ C * (n : ℝ) ^ 2) (c2 : ∀ a (u : ℤ), ((a.1 : ℕ) : ℤ) < |u| → ‖c a u‖ ≤ C * Real.exp (-(2 * σ * |(u : ℝ)|))) (u v : ℤ) :
    ‖∑ a, ∑ b, c a u * (P a b : ℂ) * c b v‖ ≤ 1000 * C ^ 2 * (n : ℝ) ^ 10 * (G0 + 1) * Real.exp (-(2 * σ * min |(u : ℝ)| |(v : ℝ)|)) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = min |u| |v| := ⟨(min |u| |v|).toNat, Int.toNat_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _))⟩
  have hqr : min |(u : ℝ)| |(v : ℝ)| = q := by
    have : ((q : ℤ) : ℝ) = ((min |u| |v| : ℤ) : ℝ) := by rw [hq]
    push_cast at this; exact this.symm
  have hqu : (q : ℤ) ≤ |u| := by rw [hq]; exact min_le_left _ _
  have hqv : (q : ℤ) ≤ |v| := by rw [hq]; exact min_le_right _ _
  rw [hqr]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(2 * σ * q)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have h4E : (1 / 4 : ℝ) ^ q ≤ E := by
    have h1 : (1 / 4 : ℝ) ≤ Real.exp (-(2 * σ)) := by
      have h2 : Real.exp (-(1 / 2)) ≤ Real.exp (-(2 * σ)) := Real.exp_le_exp.mpr (by linarith)
      refine le_trans ?_ h2
      rw [Real.exp_neg, one_div]; apply inv_anti₀ (Real.exp_pos _)
      have h3 : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      have := Real.exp_one_lt_d9; linarith
    calc (1 / 4 : ℝ) ^ q ≤ Real.exp (-(2 * σ)) ^ q := by gcongr
      _ = E := by rw [← Real.exp_nat_mul, hE]; congr 1; ring
  rw [← hE]
  have hcard := FM.card_WI hn
  have low : ∀ (w : ℤ) (a : WI n), (q : ℤ) ≤ |w| → (a.1 : ℕ) < q → ‖c a w‖ ≤ C * E := by
    intro w a h1 h2
    refine (c2 a w (by have : ((a.1 : ℕ) : ℤ) < q := by exact_mod_cast h2
                       omega)).trans ?_
    rw [hE]; gcongr
    have : ((q : ℤ) : ℝ) ≤ ((|w| : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at this; exact this
  obtain ⟨x, hx⟩ : ∃ x : ℤ → WI n → ℂ, x = fun w a => if (a.1 : ℕ) < q then 0 else c a w := ⟨_, rfl⟩
  have hxb : ∀ w a, ‖x w a‖ ≤ C * (n : ℝ) ^ 2 := fun w a => by rw [hx]; dsimp only; split_ifs <;> [(rw [norm_zero]; positivity); exact c1 a w]
  have hC2 : C ≤ C * (n : ℝ) ^ 2 := le_mul_of_one_le_right hC (one_le_pow₀ hn1)
  -- low-degree part
  have hdiff : ‖∑ a, ∑ b, c a u * (P a b : ℂ) * c b v - ∑ a, ∑ b, x u a * (P a b : ℂ) * x v b‖ ≤ 256 * (n : ℝ) ^ 8 * (C ^ 2 * (n : ℝ) ^ 2 * E) := by
    rw [← Finset.sum_sub_distrib]
    have one : ∀ a b, ‖c a u * (P a b : ℂ) * c b v - x u a * (P a b : ℂ) * x v b‖ ≤ C ^ 2 * (n : ℝ) ^ 2 * E := by
      intro a b
      have hPab : ‖(P a b : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact hP1 a b
      by_cases ha : (a.1 : ℕ) < q
      · have : x u a = 0 := by rw [hx]; exact ite_eq_left ha
        rw [this, zero_mul, zero_mul, sub_zero, norm_mul, norm_mul]
        calc _ ≤ (C * E) * 1 * (C * (n : ℝ) ^ 2) := by have := low u a hqu ha; have := c1 b v; gcongr
          _ = _ := by ring
      · by_cases hb : (b.1 : ℕ) < q
        · have : x v b = 0 := by rw [hx]; exact ite_eq_left hb
          rw [this, mul_zero, sub_zero, norm_mul, norm_mul]
          calc _ ≤ (C * (n : ℝ) ^ 2) * 1 * (C * E) := by have := low v b hqv hb; have := c1 a u; gcongr
            _ = _ := by ring
        · have e1 : x u a = c a u := by rw [hx]; exact ite_eq_right ha
          have e2 : x v b = c b v := by rw [hx]; exact ite_eq_right hb
          rw [e1, e2, sub_self, norm_zero]; positivity
    calc _ ≤ ∑ _a : WI n, ∑ _b : WI n, C ^ 2 * (n : ℝ) ^ 2 * E := norm_sum_le_of_le _ fun a _ => by
          rw [← Finset.sum_sub_distrib]; exact norm_sum_le_of_le _ fun b _ => one a b
      _ = (Fintype.card (WI n) : ℝ) * (Fintype.card (WI n) : ℝ) * (C ^ 2 * (n : ℝ) ^ 2 * E) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (16 * (n : ℝ) ^ 4) * (16 * (n : ℝ) ^ 4) * (C ^ 2 * (n : ℝ) ^ 2 * E) := by gcongr
      _ = _ := by ring
  -- high-degree part
  let Vq : Submodule ℝ (WI n → ℝ) :=
    { carrier := {y | ∀ i, (i.1 : ℕ) < q → y i = 0}
      zero_mem' := fun i _ => rfl
      add_mem' := fun {y z} hy hz i hi => by rw [Pi.add_apply, hy i hi, hz i hi, add_zero]
      smul_mem' := fun r y hy i hi => by erw [Pi.smul_apply, hy i hi, smul_zero] }
  have hm : ∀ f : ℂ → ℝ, f 0 = 0 → ∀ w, (fun a => f (x w a)) ∈ Vq := fun f hf w i hi => by
    have : x w i = 0 := by rw [hx]; exact ite_eq_left hi
    show f (x w i) = 0
    rw [this, hf]
  have hsq : ∀ f : ℂ → ℝ, (∀ z, |f z| ≤ ‖z‖) → ∀ w, (fun a => f (x w a)) ⬝ᵥ (fun a => f (x w a)) ≤ 16 * (n : ℝ) ^ 4 * (C * (n : ℝ) ^ 2) ^ 2 := fun f hf w => by
    rw [dotProduct]
    refine (Finset.sum_le_card_nsmul _ _ ((C * (n : ℝ) ^ 2) ^ 2) fun a _ => ?_).trans ?_
    · rw [← pow_two, ← sq_abs]; have := (hf (x w a)).trans (hxb w a); gcongr
    · rw [Finset.card_univ, nsmul_eq_mul]; gcongr
  obtain ⟨T, hT⟩ : ∃ T, T = 16 * (n : ℝ) ^ 4 * (C * (n : ℝ) ^ 2) ^ 2 := ⟨_, rfl⟩
  rw [← hT] at hsq
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have pq : ∀ f g : ℂ → ℝ, f 0 = 0 → g 0 = 0 → (∀ z, |f z| ≤ ‖z‖) → (∀ z, |g z| ≤ ‖z‖) → |(fun a => f (x u a)) ⬝ᵥ (P *ᵥ fun b => g (x v b))| ≤ G0 * E * T := by
    intro f g hf0 hg0 hf hg
    refine (bil_bd hP Vq (q := G0 * (1 / 4) ^ q) (fun y hy => hdec q y hy) (hm f hf0 u) (hm g hg0 v)).trans ?_
    have h1 := hsq f hf u
    have h2 := hsq g hg v
    have h3 : ((fun a => f (x u a)) ⬝ᵥ (fun a => f (x u a)) + (fun a => g (x v a)) ⬝ᵥ (fun a => g (x v a))) / 2 ≤ T := by linarith
    calc _ ≤ G0 * (1 / 4) ^ q * T := by gcongr
      _ ≤ _ := by gcongr
  have hre0 : Complex.re 0 = 0 := rfl
  have him0 : Complex.im 0 = 0 := rfl
  have hhi : ‖∑ a, ∑ b, x u a * (P a b : ℂ) * x v b‖ ≤ 4 * (G0 * E * T) := by
    have dbl : ∀ f g : ℂ → ℝ, (fun a => f (x u a)) ⬝ᵥ (P *ᵥ fun b => g (x v b)) = ∑ a, ∑ b, f (x u a) * P a b * g (x v b) := fun f g => by
      rw [dotProduct]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    have e1 : (∑ a, ∑ b, x u a * (P a b : ℂ) * x v b).re = (fun a => (x u a).re) ⬝ᵥ (P *ᵥ fun b => (x v b).re) - (fun a => (x u a).im) ⬝ᵥ (P *ᵥ fun b => (x v b).im) := by
      rw [dbl Complex.re Complex.re, dbl Complex.im Complex.im, Complex.re_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.re_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by simp [Complex.mul_re, Complex.mul_im]
    have e2 : (∑ a, ∑ b, x u a * (P a b : ℂ) * x v b).im = (fun a => (x u a).re) ⬝ᵥ (P *ᵥ fun b => (x v b).im) + (fun a => (x u a).im) ⬝ᵥ (P *ᵥ fun b => (x v b).re) := by
      rw [dbl Complex.re Complex.im, dbl Complex.im Complex.re, Complex.im_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.im_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by simp [Complex.mul_re, Complex.mul_im]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [e1, e2]
    have a1 := pq Complex.re Complex.re hre0 hre0 Complex.abs_re_le_norm Complex.abs_re_le_norm
    have a2 := pq Complex.im Complex.im him0 him0 Complex.abs_im_le_norm Complex.abs_im_le_norm
    have a3 := pq Complex.re Complex.im hre0 him0 Complex.abs_re_le_norm Complex.abs_im_le_norm
    have a4 := pq Complex.im Complex.re him0 hre0 Complex.abs_im_le_norm Complex.abs_re_le_norm
    have b1 := abs_sub ((fun a => (x u a).re) ⬝ᵥ (P *ᵥ fun b => (x v b).re)) ((fun a => (x u a).im) ⬝ᵥ (P *ᵥ fun b => (x v b).im))
    have b2 := abs_add_le ((fun a => (x u a).re) ⬝ᵥ (P *ᵥ fun b => (x v b).im)) ((fun a => (x u a).im) ⬝ᵥ (P *ᵥ fun b => (x v b).re))
    linarith
  have h1 := norm_add_le (∑ a, ∑ b, c a u * (P a b : ℂ) * c b v - ∑ a, ∑ b, x u a * (P a b : ℂ) * x v b) (∑ a, ∑ b, x u a * (P a b : ℂ) * x v b)
  rw [sub_add_cancel] at h1
  refine h1.trans ((add_le_add hdiff hhi).trans ?_)
  have hn8 : (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 10 := pow_le_pow_right₀ hn1 (by norm_num)
  calc _ = 256 * C ^ 2 * (n : ℝ) ^ 10 * E + 64 * C ^ 2 * (n : ℝ) ^ 8 * G0 * E := by rw [hT]; ring
    _ ≤ 1000 * C ^ 2 * (n : ℝ) ^ 10 * E + 1000 * C ^ 2 * (n : ℝ) ^ 10 * G0 * E := by gcongr <;> norm_num
    _ = _ := by ring

theorem hs_int {p : Type*} [Fintype p] {T : S2 → p → ℝ} (hTc : ∀ a, Continuous fun η => T η a) {κ X : ℝ} (hκ : 0 < κ) (hX : 0 ≤ X)
    (hlow : ∀ x : p → ℝ, κ * (x ⬝ᵥ x) ≤ ∫ η, (T η ⬝ᵥ x) ^ 2 ∂sigma2) (P : Matrix p p ℝ) (hb : ∀ η η', |T η ⬝ᵥ (P *ᵥ T η')| ≤ X) :
    κ ^ 2 * fs P ≤ (4 * Real.pi * X) ^ 2 := by
  have hs : sigma2.real univ = 4 * Real.pi := sigma2_univ
  have hc : ∀ x : p → ℝ, Continuous fun η => T η ⬝ᵥ x := fun x => by
    unfold dotProduct; exact continuous_finsetSum _ fun a _ => (hTc a).mul continuous_const
  have hI : ∀ f : S2 → ℝ, Continuous f → Integrable f sigma2 := fun f hf => by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => hM x (mem_univ x))
  have h1 : ∀ η', κ * ((P *ᵥ T η') ⬝ᵥ (P *ᵥ T η')) ≤ 4 * Real.pi * X ^ 2 := by
    intro η'
    refine (hlow _).trans ?_
    calc _ ≤ ∫ _η : S2, X ^ 2 ∂sigma2 := by
          refine integral_mono (hI _ ((hc _).pow 2)) (integrable_const _) fun η => ?_
          show (T η ⬝ᵥ (P *ᵥ T η')) ^ 2 ≤ X ^ 2
          rw [← sq_abs]; have := hb η η'; gcongr
      _ = _ := by rw [integral_const, smul_eq_mul, hs]
  have h2 : κ * fs P ≤ ∫ η', (P *ᵥ T η') ⬝ᵥ (P *ᵥ T η') ∂sigma2 := by
    have e : ∀ η', (P *ᵥ T η') ⬝ᵥ (P *ᵥ T η') = ∑ a, (T η' ⬝ᵥ P a) ^ 2 := fun η' => by
      rw [dotProduct]; exact Finset.sum_congr rfl fun a _ => by rw [mulVec, dotProduct_comm (P a), pow_two]
    simp_rw [e]
    have hsum := integral_finsetSum (μ := sigma2) Finset.univ (f := fun a η => (T η ⬝ᵥ P a) ^ 2) fun a _ => hI _ ((hc _).pow 2)
    try simp only at hsum
    rw [hsum, fs, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => le_trans (le_of_eq ?_) (hlow (P a))
    rw [dotProduct]; congr 1; exact Finset.sum_congr rfl fun b _ => pow_two _
  have h3 : κ * ∫ η', (P *ᵥ T η') ⬝ᵥ (P *ᵥ T η') ∂sigma2 ≤ 4 * Real.pi * (4 * Real.pi * X ^ 2) := by
    rw [← integral_const_mul]
    calc _ ≤ ∫ _η : S2, 4 * Real.pi * X ^ 2 ∂sigma2 := by
          refine integral_mono ((hI _ ?_).const_mul _) (integrable_const _) h1
          have e : (fun η' => (P *ᵥ T η') ⬝ᵥ (P *ᵥ T η')) = fun η' => ∑ a, (T η' ⬝ᵥ P a) ^ 2 := funext fun η' => by
            rw [dotProduct]; exact Finset.sum_congr rfl fun a _ => by rw [mulVec, dotProduct_comm (P a), pow_two]
          rw [e]; exact continuous_finsetSum _ fun a _ => (hc _).pow 2
      _ = _ := by rw [integral_const, smul_eq_mul, hs]
  calc κ ^ 2 * fs P = κ * (κ * fs P) := by ring
    _ ≤ κ * ∫ η', (P *ᵥ T η') ⬝ᵥ (P *ᵥ T η') ∂sigma2 := by gcongr
    _ ≤ _ := h3
    _ = _ := by ring

namespace FM

/-- **Lower bound for the trace**. -/
theorem tr_low (F : FM) (hbR : F.b ≤ F.R / 100) (hR1 : F.R ≤ 1) : ∃ κ ε₀ : ℝ, 0 < κ ∧ 0 < ε₀ ∧ ∀ (n l0 : ℕ), 8 ≤ n → ∀ Kb : XR F.R →L[ℂ] XR F.R, KB F Kb → ‖Kb‖ ≤ ε₀ →
    ∀ x : WI n → ℝ, κ * (x ⬝ᵥ x) ≤ ∫ η : S2, ((fun a => F.TT n (l0 := l0) Kb Kb ((F.R * (1 - 2 / n)) • (η : E3)) (Sum.inl a)) ⬝ᵥ x) ^ 2 ∂sigma2 := by
  classical
  have hR := F.hR
  have hpi := Real.pi_pos
  obtain ⟨CV, hCV, HV⟩ := Vz_norm F.k F.R
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = Real.exp (-8) := ⟨_, rfl⟩
  have hc10 : 0 < c1 := by rw [hc1]; exact Real.exp_pos _
  obtain ⟨ε₀, hε⟩ : ∃ ε₀, ε₀ = Real.sqrt (c1 / (64 * Real.pi)) / (CV + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε₀ := by rw [hε]; positivity
  refine ⟨c1 / 4, ε₀, by positivity, hε0, fun n l0 hn Kb hKb hKs x => ?_⟩
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = F.R * (1 - 2 / (n : ℝ)) := ⟨_, rfl⟩
  have hx4 : 2 / (n : ℝ) ≤ 1 / 4 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hx0 : 0 < 2 / (n : ℝ) := by positivity
  have hr1 : F.R / 2 ≤ r := by rw [hr]; nlinarith
  have hr2 : r ≤ F.R := by rw [hr]; nlinarith
  have hr0 : 0 < r := by linarith
  rw [← hr]
  have hKh := hKb.half
  have hI : ∀ f : S2 → ℝ, Continuous f → Integrable f sigma2 := fun f hf => by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => hM x (mem_univ x))
  obtain ⟨lam, hlam⟩ : ∃ lam : WI n → ℝ, lam = fun a => (Real.sqrt (alSq a.1 F.k F.R))⁻¹ * sbj a.1 (F.k * r) := ⟨_, rfl⟩
  have hlam2 : ∀ a, c1 ≤ lam a ^ 2 := by
    intro a
    have h1 := trace_sv_lower a.1 F.hk hR F.hkR (ρ := 1 - 2 / (n : ℝ)) (by linarith) (by linarith)
    have h2 : lam a ^ 2 = sbj a.1 (F.k * F.R * (1 - 2 / n)) ^ 2 / alSq a.1 F.k F.R := by
      rw [hlam]; dsimp only
      rw [mul_pow, inv_pow, Real.sq_sqrt (alSq_pos a.1 F.hk hR F.hkR).le, hr, ← mul_assoc]; ring
    rw [h2]; refine le_trans ?_ h1
    have h3 : Real.exp (-8) ≤ (1 - 2 / (n : ℝ)) ^ (2 * (a.1 : ℕ)) := by
      have hal : ((a.1 : ℕ) : ℝ) ≤ n := by have := a.1.2; exact_mod_cast (by omega : (a.1 : ℕ) ≤ n)
      have h4 : Real.exp (-(4 / (n : ℝ))) ≤ 1 - 2 / (n : ℝ) := by
        have h5 := Real.abs_exp_sub_one_sub_id_le (x := -(4 / (n : ℝ))) (by rw [abs_neg, abs_of_pos (by positivity), div_le_one hn0]; linarith)
        have h6 := (abs_le.mp h5).2
        have h7 : (-(4 / (n : ℝ))) ^ 2 ≤ 2 / (n : ℝ) := by
          rw [neg_sq, div_pow, div_le_div_iff₀ (by positivity) hn0]; nlinarith
        have h8 : 4 / (n : ℝ) = 2 / n + 2 / n := by ring
        linarith
      calc Real.exp (-8) ≤ Real.exp (((2 * (a.1 : ℕ) : ℕ) : ℝ) * -(4 / n)) := by
            apply Real.exp_le_exp.mpr; push_cast
            have : 2 * ((a.1 : ℕ) : ℝ) * (4 / n) ≤ 8 := by
              calc 2 * ((a.1 : ℕ) : ℝ) * (4 / n) ≤ 2 * n * (4 / n) := by gcongr
                _ = 8 := by field_simp; norm_num
            linarith
        _ = Real.exp (-(4 / (n : ℝ))) ^ (2 * (a.1 : ℕ)) := by rw [Real.exp_nat_mul]
        _ ≤ _ := by gcongr
    rw [hc1]; refine h3.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h5 : F.R ^ 3 ≤ 1 := pow_le_one₀ hR.le hR1
    have h6 : (0 : ℝ) ≤ (1 - 2 / (n : ℝ)) ^ (2 * (a.1 : ℕ)) := by
      have : 0 ≤ 1 - 2 / (n : ℝ) := by linarith
      positivity
    have h7 : (0 : ℝ) ≤ ((a.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc _ ≤ (1 - 2 / (n : ℝ)) ^ (2 * (a.1 : ℕ)) * 1 := by gcongr
      _ ≤ _ := by nlinarith
  -- regular wave part
  obtain ⟨u, hu⟩ : ∃ u : S2 → ℝ, u = fun η => ∑ a, x a * lam a * res (ph a.1 a.2) η := ⟨_, rfl⟩
  have huc : Continuous u := by rw [hu]; exact continuous_finsetSum _ fun a _ => continuous_const.mul (res_cont (ph_SH _ _))
  have hu2 : c1 * (x ⬝ᵥ x) ≤ ∫ η, u η ^ 2 ∂sigma2 := by
    have e : ∀ η, u η ^ 2 = ∑ a, ∑ b, (x a * lam a) * (x b * lam b) * (res (ph a.1 a.2) η * res (ph b.1 b.2) η) := fun η => by
      rw [hu, pow_two, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have i1 : ∀ a b : WI n, Integrable (fun η => (x a * lam a) * (x b * lam b) * (res (ph a.1 a.2) η * res (ph b.1 b.2) η)) sigma2 := fun a b =>
      hI _ (continuous_const.mul ((res_cont (ph_SH _ _)).mul (res_cont (ph_SH _ _))))
    simp_rw [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i1 a b]
    simp_rw [integral_finsetSum _ fun b _ => i1 _ b, integral_const_mul, ph_ON']
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right hb.symm, mul_zero]) (by simp), ite_eq_left rfl, mul_one]
    have := hlam2 a; have := mul_self_nonneg (x a)
    nlinarith
  -- core correction
  obtain ⟨w, hw⟩ : ∃ w : S2 → ℝ, w = fun η : S2 => (fun a => F.TT n (l0 := l0) Kb Kb (r • (η : E3)) (Sum.inl a)) ⬝ᵥ x - u η := ⟨_, rfl⟩
  have hTc : Continuous fun η : S2 => (fun a => F.TT n (l0 := l0) Kb Kb (r • (η : E3)) (Sum.inl a)) ⬝ᵥ x := by
    unfold dotProduct
    exact continuous_finsetSum _ fun a _ => (TT_cont (l0 := l0) hbR hKb hr1 hr2 (Sum.inl a)).mul continuous_const
  have hwc : Continuous w := by rw [hw]; exact hTc.sub huc
  have hwb : ∀ η, w η ^ 2 ≤ c1 / (16 * Real.pi) * (x ⬝ᵥ x) := by
    intro η
    obtain ⟨X, hX⟩ : ∃ X : XR F.R, X = ∑ a, (x a : ℂ) • F.h n a := ⟨_, rfl⟩
    have hXn : ‖X‖ ^ 2 = x ⬝ᵥ x := by
      have h1 := (F.h_on n).inner_sum (fun c => (x c : ℂ)) (fun c => (x c : ℂ)) Finset.univ
      rw [← hX, inner_self_eq_norm_sq_to_K] at h1
      have h3 : ∑ c, (starRingEnd ℂ) (x c : ℂ) * (x c : ℂ) = ((x ⬝ᵥ x : ℝ) : ℂ) := by
        rw [dotProduct]; push_cast; exact Finset.sum_congr rfl fun c _ => by rw [Complex.conj_ofReal]
      rw [h3] at h1; exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h1)
    have hsum : ∑ a, (x a : ℂ) • F.Uc n Kb a = ivO ((Vre F.k F.R).comp Kb) X := by rw [hX, map_sum]; simp only [map_smul]; rfl
    have hw1 : (w η : ℂ) = pair (muR F.R) (Vz F.k F.R (r • (η : E3))) (Kb (ivO ((Vre F.k F.R).comp Kb) X)) := by
      rw [← hsum, map_sum, map_sum]; simp only [map_smul, smul_eq_mul]
      rw [hw, hu]; dsimp only
      rw [dotProduct, ← Finset.sum_sub_distrib]; push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Ut_real' hKh hKb.real a, Ut0_eq, hx_sphere a hr0 η, hlam]; push_cast; ring
    have h2 : |w η| ≤ CV * (ε₀ * (2 * ‖X‖)) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hw1]
      refine (pair_le _ _ _).trans (mul_le_mul (HV _) ?_ (norm_nonneg _) hCV)
      exact (Kb.le_opNorm _).trans (by have := (ivO_spec (VK_half hKh)).2.2 X; gcongr)
    have h3 : CV * ε₀ ≤ Real.sqrt (c1 / (64 * Real.pi)) := by
      rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)]
      have := Real.sqrt_nonneg (c1 / (64 * Real.pi)); nlinarith
    rw [← sq_abs]
    calc |w η| ^ 2 ≤ (CV * (ε₀ * (2 * ‖X‖))) ^ 2 := by gcongr
      _ = (CV * ε₀) ^ 2 * (4 * ‖X‖ ^ 2) := by ring
      _ ≤ Real.sqrt (c1 / (64 * Real.pi)) ^ 2 * (4 * ‖X‖ ^ 2) := by gcongr
      _ = _ := by rw [Real.sq_sqrt (by positivity), hXn]; field_simp; ring_nf
  have hw2 : ∫ η, w η ^ 2 ∂sigma2 ≤ c1 / 4 * (x ⬝ᵥ x) := by
    calc _ ≤ ∫ _η : S2, c1 / (16 * Real.pi) * (x ⬝ᵥ x) ∂sigma2 := integral_mono (hI _ (hwc.pow 2)) (integrable_const _) hwb
      _ = _ := by rw [integral_const, smul_eq_mul, sigma2_univ]; field_simp; norm_num
  have h1 : ∫ η, (1 / 2 * u η ^ 2 - w η ^ 2) ∂sigma2 ≤ ∫ η : S2, ((fun a => F.TT n (l0 := l0) Kb Kb (r • (η : E3)) (Sum.inl a)) ⬝ᵥ x) ^ 2 ∂sigma2 := by
    refine integral_mono (hI _ ((continuous_const.mul (huc.pow 2)).sub (hwc.pow 2))) (hI _ (hTc.pow 2)) fun η => ?_
    have e : (fun a => F.TT n (l0 := l0) Kb Kb (r • (η : E3)) (Sum.inl a)) ⬝ᵥ x = u η + w η := by rw [hw]; ring
    show 1 / 2 * u η ^ 2 - w η ^ 2 ≤ ((fun a => F.TT n (l0 := l0) Kb Kb (r • (η : E3)) (Sum.inl a)) ⬝ᵥ x) ^ 2
    rw [e]; nlinarith [sq_nonneg (u η + 2 * w η)]
  have hsub := integral_sub (μ := sigma2) (hI (fun η => 1 / 2 * u η ^ 2) (continuous_const.mul (huc.pow 2))) (hI (fun η => w η ^ 2) (hwc.pow 2))
  rw [hsub, integral_const_mul] at h1
  linarith

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.k_bd
#print axioms PaperVerify.IM8.hs_int
#print axioms PaperVerify.IM8.FM.tr_low
