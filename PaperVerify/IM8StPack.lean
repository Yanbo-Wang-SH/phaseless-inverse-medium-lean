import PaperVerify.IM8StHol
import PaperVerify.IM8PlFinal

/-!
# steerlem, Step 4: verification of `PolesHyp`

* `HExt.line`, `HExt.lip`: holomorphic extension along real lines, local Lipschitz bounds;
* `Pk`: the fields `T₀, φ₀` and the kernel `ρ` at zero exterior potential have extensions on the annulus
  (separately in each variable); `pk_hext`: so do `𝒟₀, 𝒫, H`;
* **`poles_of_pk`**: all hypotheses of lem:poles follow.
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8

theorem embC_norm (x : E3) : ‖embC x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
    rw [embC, Complex.norm_real]; exact PiLp.norm_apply_le x i

theorem embC_ln (w e : E3) (t : ℝ) : embC (w + t • e) = embC w + (t : ℂ) • embC e := by
  funext i; simp [embC]

namespace HExt
variable {S : Set E3} {δ β M : ℝ} {f : E3 → ℂ} {F : (Fin 3 → ℂ) → ℂ}

theorem line (h : HExt S δ β M f F) {w e : E3} (hw : w ∈ S) (he : ‖e‖ ≤ 1) :
    DifferentiableOn ℂ (fun t : ℂ => F (embC w + t • embC e)) (ball 0 δ) ∧
    (∀ d' ≤ δ, ∀ t : ℂ, ‖t‖ < d' → ‖F (embC w + t • embC e)‖ ≤ M * Real.exp (β * d')) ∧
    ∀ t : ℝ, w + t • e ∈ S → F (embC w + (t : ℂ) • embC e) = f (w + t • e) := by
  have hn : ∀ t : ℂ, ‖(embC w + t • embC e) - embC w‖ ≤ ‖t‖ := fun t => by
    rw [add_sub_cancel_left, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((embC_norm e).trans he)
  refine ⟨?_, fun d' hd t ht => h.bd d' hd w hw _ ((hn t).trans_lt ht), fun t ht => by rw [← embC_ln, h.re _ ht]⟩
  refine h.df.comp (f := fun t : ℂ => embC w + t • embC e) (by fun_prop) fun t ht => ?_
  simp only [Eeta, mem_iUnion, mem_ball, dist_eq_norm]
  exact ⟨w, hw, (hn t).trans_lt (by simpa using ht)⟩

theorem lip (h : HExt S δ β M f F) (hM : 0 ≤ M) {d1 : ℝ} (h0 : 0 < d1) (h1 : d1 ≤ δ) {x y : E3} (hx : x ∈ S) (hy : y ∈ S) (hxy : dist y x < d1) :
    ‖f y - f x‖ ≤ 2 * (M * Real.exp (β * d1)) / d1 * dist y x := by
  rcases eq_or_ne y x with rfl | hne
  · simp
  have hr : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨e, he⟩ : ∃ e, e = ‖y - x‖⁻¹ • (y - x) := ⟨_, rfl⟩
  have he1 : ‖e‖ ≤ 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hye : x + ‖y - x‖ • e = y := by erw [he, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
  obtain ⟨l1, l2, l3⟩ := h.line hx he1
  have g0 : F (embC x + ((0 : ℝ) : ℂ) • embC e) = f x := by have := l3 0 (by simpa using hx); simpa using this
  have g1 : F (embC x + ((‖y - x‖ : ℝ) : ℂ) • embC e) = f y := by have := l3 ‖y - x‖ (by rw [hye]; exact hy); rw [hye] at this; exact this
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun t : ℂ => F (embC x + t • embC e)) (c := 0) (z := ((‖y - x‖ : ℝ) : ℂ)) (R₁ := d1)
    (R₂ := 2 * (M * Real.exp (β * d1))) (l1.mono (ball_subset_ball h1)) (fun t ht => by
      rw [mem_closedBall, dist_eq_norm]
      have a1 := l2 d1 h1 t (by simpa using ht)
      have a2 := l2 d1 h1 0 (by simpa using h0)
      exact (norm_sub_le _ _).trans (by linarith)) (by
      rw [mem_ball_zero_iff, Complex.norm_real, norm_norm, ← dist_eq_norm]; exact hxy)
  beta_reduce at hs
  rw [g1, ← Complex.ofReal_zero, g0, dist_eq_norm, dist_eq_norm, ← Complex.ofReal_sub, sub_zero, Complex.norm_real, norm_norm, ← dist_eq_norm y x] at hs
  exact hs

end HExt

/-! ## Extension data for the fields and the kernel -/

structure Pk {ι : Type} (S : Set E3) (δ β M : ℝ) (T0 : ι → E3 → ℝ) (φ0 : ι → E3 → ℂ) (ρ : ι → E3 → E3 → ℂ) : Prop where
  t : ∀ i, ∃ F, HExt S δ β M (fun x => (T0 i x : ℂ)) F
  p : ∀ i, ∃ F, HExt S δ β M (φ0 i) F
  r1 : ∀ i, ∀ x ∈ S, ∃ F, HExt S δ β M (fun z => ρ i z x) F
  r2 : ∀ i, ∀ z ∈ S, ∃ F, HExt S δ β M (fun x => ρ i z x) F
  bt : ∀ i, ∀ x ∈ S, |T0 i x| ≤ M
  bp : ∀ i, ∀ x ∈ S, ‖φ0 i x‖ ≤ M

variable {ι : Type} [Fintype ι]

noncomputable def D00 (N : ι → ι → ℝ) (T0 : ι → E3 → ℝ) (z : E3) : ℝ := ∑ i, ∑ j, T0 i z * N i j * T0 j z
noncomputable def PPs (N : ι → ι → ℝ) (T0 : ι → E3 → ℝ) (z x : E3) : ℝ := 2 * ∑ i, ∑ j, T0 i z * N i j * T0 j x
noncomputable def HH (N : ι → ι → ℝ) (T0 : ι → E3 → ℝ) (φ0 : ι → E3 → ℂ) (ρ : ι → E3 → E3 → ℂ) (z x : E3) : ℝ :=
  2 * ∑ i, ∑ j, T0 i z * N i j * (ρ j z x * φ0 j x).re

theorem dbl_hext {S : Set E3} {δ β M : ℝ} {g : ι → ι → E3 → ℝ} {m : ℝ} (hM : 0 ≤ M) (hm : (Fintype.card ι : ℝ) ≤ m)
    (h : ∀ i j, ∃ F, HExt S δ β M (fun x => (g i j x : ℂ)) F) :
    ∃ F, HExt S δ β (m ^ 2 * M) (fun x => ((∑ i, ∑ j, g i j x : ℝ) : ℂ)) F := by
  choose F hF using h
  have h1 := HExt.sum (S := S) (δ := δ) (β := β) Finset.univ (M := fun _ : ι => ∑ _j : ι, M) fun i _ =>
    HExt.sum (S := S) (δ := δ) (β := β) Finset.univ (M := fun _ : ι => M) fun j _ => hF i j
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  have e : ∑ _i : ι, ∑ _j : ι, M = (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * M := by simp; ring
  rw [e] at h1
  refine ⟨_, (h1.mono (by positivity) ?_ le_rfl).congr fun x _ => by push_cast; rfl⟩
  rw [pow_two]; gcongr

theorem pk_hext {S : Set E3} {δ β M : ℝ} {T0 : ι → E3 → ℝ} {φ0 : ι → E3 → ℂ} {ρ : ι → E3 → E3 → ℂ} (H : Pk S δ β M T0 φ0 ρ)
    {N : ι → ι → ℝ} (hN : ∀ i j, |N i j| ≤ 1) {m : ℝ} (hM : 1 ≤ M) (hβ : 0 ≤ β) (hm : (Fintype.card ι : ℝ) ≤ m) :
    (∃ F, HExt S δ (3 * β) (m ^ 2 * (2 * M ^ 3)) (fun z => (D00 N T0 z : ℂ)) F) ∧
    (∀ x ∈ S, ∃ F, HExt S δ (3 * β) (m ^ 2 * (2 * M ^ 3)) (fun z => (PPs N T0 z x : ℂ)) F) ∧
    (∀ z ∈ S, ∃ F, HExt S δ (3 * β) (m ^ 2 * (2 * M ^ 3)) (fun x => (PPs N T0 z x : ℂ)) F) ∧
    (∀ x ∈ S, ∃ F, HExt S δ (3 * β) (m ^ 2 * (2 * M ^ 3)) (fun z => (HH N T0 φ0 ρ z x : ℂ)) F) ∧
    (∀ z ∈ S, ∃ F, HExt S δ (3 * β) (m ^ 2 * (2 * M ^ 3)) (fun x => (HH N T0 φ0 ρ z x : ℂ)) F) ∧
    ∀ z ∈ S, ∀ x ∈ S, |PPs N T0 z x| ≤ m ^ 2 * (2 * M ^ 3) := by
  have hM0 : 0 ≤ M := by linarith
  have hM12 : M ≤ M ^ 2 := by nlinarith
  have hM13 : M ≤ M ^ 3 := by have : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
                              linarith
  have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
  have hB : 0 ≤ 2 * M ^ 3 := by positivity
  -- bound for a constant multiple
  have cst : ∀ {f : E3 → ℂ} {F : (Fin 3 → ℂ) → ℂ} {β1 M1 : ℝ} (c : ℝ), HExt S δ β1 M1 f F → 0 ≤ M1 → |c| * M1 ≤ 2 * M ^ 3 → β1 ≤ 3 * β →
      ∃ G, HExt S δ (3 * β) (2 * M ^ 3) (fun x => (c : ℂ) * f x) G := fun {f F β1 M1} c h h0 h1 h2 =>
    ⟨_, (h.const_mul (c : ℂ)).mono (by positivity) (by rw [Complex.norm_real]; exact h1) h2⟩
  refine ⟨?_, fun x hx => ?_, fun z hz => ?_, fun x hx => ?_, fun z hz => ?_, fun z hz x hx => ?_⟩
  · refine dbl_hext hB hm fun i j => ?_
    obtain ⟨F1, h1⟩ := H.t i; obtain ⟨F2, h2⟩ := H.t j
    obtain ⟨G, hG⟩ := cst (N i j) (h1.mul h2 hM0) (by positivity) (by have := hN i j; calc |N i j| * (M * M) ≤ 1 * (M * M) := by gcongr
                                                                                       _ ≤ _ := by nlinarith) (by linarith)
    exact ⟨G, hG.congr fun x _ => by push_cast; ring⟩
  · have e : (fun z => (PPs N T0 z x : ℂ)) = fun z => ((∑ i, ∑ j, 2 * N i j * T0 j x * T0 i z : ℝ) : ℂ) := by
      funext z; congr 1; rw [PPs, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine dbl_hext hB hm fun i j => ?_
    obtain ⟨F1, h1⟩ := H.t i
    obtain ⟨G, hG⟩ := cst (2 * N i j * T0 j x) h1 hM0 (by
      rw [abs_mul, abs_mul, abs_two]; have := hN i j; have := H.bt j x hx
      calc _ ≤ 2 * 1 * M * M := by gcongr
        _ ≤ _ := by nlinarith) (by linarith)
    exact ⟨G, hG.congr fun x _ => by push_cast; ring⟩
  · have e : (fun x => (PPs N T0 z x : ℂ)) = fun x => ((∑ i, ∑ j, 2 * T0 i z * N i j * T0 j x : ℝ) : ℂ) := by
      funext x; congr 1; rw [PPs, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine dbl_hext hB hm fun i j => ?_
    obtain ⟨F1, h1⟩ := H.t j
    obtain ⟨G, hG⟩ := cst (2 * T0 i z * N i j) h1 hM0 (by
      rw [abs_mul, abs_mul, abs_two]; have := hN i j; have := H.bt i z hz
      calc _ ≤ 2 * M * 1 * M := by gcongr
        _ ≤ _ := by nlinarith) (by linarith)
    exact ⟨G, hG.congr fun x _ => by push_cast; ring⟩
  · have e : (fun z => (HH N T0 φ0 ρ z x : ℂ)) = fun z => ((∑ i, ∑ j, 2 * N i j * (T0 i z * (φ0 j x * ρ j z x).re) : ℝ) : ℂ) := by
      funext z; congr 1; rw [HH, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (φ0 j x)]; ring
    rw [e]
    refine dbl_hext hB hm fun i j => ?_
    obtain ⟨F1, h1⟩ := H.t i; obtain ⟨F2, h2⟩ := H.r1 j x hx
    have h3 := ((h2.const_mul (φ0 j x)).mono (M' := M * M) (by positivity) (by have := H.bp j x hx; gcongr) le_rfl).real
    obtain ⟨G, hG⟩ := cst (2 * N i j) (h1.mul h3 hM0) (by positivity) (by
      rw [abs_mul, abs_two]; have := hN i j
      calc _ ≤ 2 * 1 * (M * (M * M)) := by gcongr
        _ = _ := by ring) (by linarith)
    exact ⟨G, hG.congr fun x _ => by push_cast; ring⟩
  · have e : (fun x => (HH N T0 φ0 ρ z x : ℂ)) = fun x => ((∑ i, ∑ j, 2 * T0 i z * N i j * (ρ j z x * φ0 j x).re : ℝ) : ℂ) := by
      funext x; congr 1; rw [HH, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine dbl_hext hB hm fun i j => ?_
    obtain ⟨F1, h1⟩ := H.r2 j z hz; obtain ⟨F2, h2⟩ := H.p j
    obtain ⟨G, hG⟩ := cst (2 * T0 i z * N i j) (h1.mul h2 hM0).real (by positivity) (by
      rw [abs_mul, abs_mul, abs_two]; have := hN i j; have := H.bt i z hz
      calc _ ≤ 2 * M * 1 * (M * M) := by gcongr
        _ = _ := by ring) (by linarith)
    exact ⟨G, hG.congr fun x _ => by push_cast; ring⟩
  · rw [PPs, abs_mul, abs_two]
    have h1 : |∑ i, ∑ j, T0 i z * N i j * T0 j x| ≤ ∑ _i : ι, ∑ _j : ι, M * 1 * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_mul]; have := hN i j; have := H.bt i z hz; have := H.bt j x hx; gcongr))
    have h2 : ∑ _i : ι, ∑ _j : ι, M * 1 * M = (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * M ^ 2 := by simp; ring
    rw [h2] at h1
    have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
    calc _ ≤ 2 * (m * m * M ^ 3) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring

theorem num_loc {n : ℕ} {R δ β c₀ dn : ℝ} (hn : 1 ≤ n) (hc : c₀ = min (R / 4) (δ / 4)) (hR : 0 < R) (hδ : 0 < δ) (hβ : β = 135 * n / R)
    (hdn : dn = (n : ℝ) ^ (-10 : ℤ)) : 0 < c₀ * dn ∧ 4 * (c₀ * dn) ≤ δ ∧ 3 * β * (4 * (c₀ * dn)) ≤ 405 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 < c₀ := by rw [hc]; positivity
  have hd0 : 0 < dn := by rw [hdn]; positivity
  have hdn1 : dn * n ≤ 1 := by
    rw [hdn, ← zpow_add_one₀ (by positivity)]; exact zpow_le_one_of_nonpos₀ hn1 (by norm_num)
  have hd1 : dn ≤ 1 := by nlinarith
  have hcR : 4 * c₀ ≤ R := by have : c₀ ≤ R / 4 := by rw [hc]; exact min_le_left _ _
                              linarith
  have hcδ : 4 * c₀ ≤ δ := by have : c₀ ≤ δ / 4 := by rw [hc]; exact min_le_right _ _
                              linarith
  refine ⟨by positivity, by nlinarith, ?_⟩
  rw [hβ]
  calc 3 * (135 * (n : ℝ) / R) * (4 * (c₀ * dn)) = 405 * ((4 * c₀) / R) * (dn * n) := by ring
    _ ≤ 405 * 1 * 1 := by gcongr; exact (div_le_one hR).mpr hcR
    _ = 405 := by norm_num

/-- Joint Lipschitz bound. -/
theorem joint_lip {S : Set E3} {δ β M : ℝ} {G : E3 → E3 → ℝ} (h1 : ∀ x ∈ S, ∃ F, HExt S δ β M (fun z => (G z x : ℂ)) F)
    (h2 : ∀ z ∈ S, ∃ F, HExt S δ β M (fun x => (G z x : ℂ)) F) (hM : 0 ≤ M) {d1 : ℝ} (hd0 : 0 < d1) (hd1 : d1 ≤ δ)
    {z z' x x' : E3} (hz : z ∈ S) (hz' : z' ∈ S) (hx : x ∈ S) (hx' : x' ∈ S) (a1 : dist z z' < d1) (a2 : dist x x' < d1) :
    |G z x - G z' x'| ≤ 2 * (M * Real.exp (β * d1)) / d1 * (dist z z' + dist x x') := by
  obtain ⟨F1, k1⟩ := h1 x hx
  obtain ⟨F2, k2⟩ := h2 z' hz'
  have b1 := k1.lip hM hd0 hd1 hz' hz a1
  have b2 := k2.lip hM hd0 hd1 hx' hx a2
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at b1 b2
  have e : G z x - G z' x' = (G z x - G z' x) + (G z' x - G z' x') := by ring
  rw [e, mul_add]
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.HExt.lip
#print axioms PaperVerify.IM8.pk_hext
#print axioms PaperVerify.IM8.joint_lip
