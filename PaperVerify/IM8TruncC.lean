import PaperVerify.IM8TruncB
import PaperVerify.IM8Planch

/-!
# prop:trunc (with data on the shell)

**`trunc_fun`**: for `T ≥ T₁`, `‖q₁−q₂‖²_{L²} ≤ C e^{CT} F² + C T^{−2s} ∫(1+|η|²)^s|𝓕(q₁−q₂)|²`,
`F = sup_{Sh²}|W₁−W₂|`. The low modes use `mode_bound`, the sum of the remainders uses `sample_double` (in place of
lem:sum and (eq:R)), the high-frequency tail uses `sample_weight`, and the last step is absorption.
-/

open MeasureTheory Metric Set Filter FourierTransform
open scoped Real ENNReal RealInnerProductSpace BoundedContinuousFunction Topology

namespace PaperVerify.IM8

theorem sq_add2 (x y : ℝ≥0∞) : (x + y) ^ (2 : ℝ) ≤ 2 * (x ^ (2 : ℝ) + y ^ (2 : ℝ)) := by
  have := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 2) (by norm_num)
  norm_num at this ⊢; exact this

theorem sq_add4 (x y z w : ℝ≥0∞) : (x + y + z + w) ^ (2 : ℝ) ≤
    4 * (x ^ (2 : ℝ) + y ^ (2 : ℝ) + z ^ (2 : ℝ) + w ^ (2 : ℝ)) := by
  have h1 := sq_add2 (x + y) (z + w)
  have h2 := sq_add2 x y
  have h3 := sq_add2 z w
  have e : x + y + z + w = (x + y) + (z + w) := by ring
  rw [e]
  calc _ ≤ 2 * ((x + y) ^ (2 : ℝ) + (z + w) ^ (2 : ℝ)) := h1
    _ ≤ 2 * (2 * (x ^ (2 : ℝ) + y ^ (2 : ℝ)) + 2 * (z ^ (2 : ℝ) + w ^ (2 : ℝ))) := by gcongr
    _ = _ := by ring

/-- Upper bound for the lattice weight. -/
theorem wg_nuS_le (O : E3 ≃ₗᵢ[ℝ] E3) {κ s : ℝ} (hκ : 0 < κ) (hs0 : 0 ≤ s) (hs : s ≤ κ) (m : Fin 3 → ℤ) :
    wg (nuS O κ s m) ≤ 2 * (1 + κ ^ 2) ^ 2 * jap2 m := by
  unfold nuS; rw [wg_iso]
  have h1 := wg_add (κ • zv m) (s • ee)
  have h2 : wg (κ • zv m) ≤ (1 + κ ^ 2) * jap2 m := by
    rw [← wg_zv]; unfold wg
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ, mul_pow]
    nlinarith [sq_nonneg κ, sq_nonneg ‖zv m‖, mul_nonneg (sq_nonneg κ) (sq_nonneg ‖zv m‖)]
  have h3 : wg (s • ee) ≤ 1 + κ ^ 2 := by
    unfold wg; rw [norm_smul, ee_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hs0]
    have := pow_le_pow_left₀ hs0 hs 2; linarith
  have hj := jap2_pos m
  calc _ ≤ 2 * wg (κ • zv m) * wg (s • ee) := h1
    _ ≤ 2 * ((1 + κ ^ 2) * jap2 m) * (1 + κ ^ 2) := by
        have := wg_pos (s • ee); have := wg_pos (κ • zv m); gcongr
    _ = _ := by ring

/-- Cauchy–Schwarz for the remainder. -/
theorem rem_cs {κ : ℝ} (hκ : 0 < κ) : ∃ Cw : ℝ≥0∞, Cw ≠ ⊤ ∧ ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (s : ℝ), 0 ≤ s → s ≤ κ →
    ∀ (c : (Fin 3 → ℤ) → ℂ) (P : E3 → ℂ) (ξ : E3),
      ‖∑' m, c m * P (ξ - nuS O κ s m)‖ₑ ^ (2 : ℝ) ≤
        Cw * Sw c * ∑' m, Jw 2 (nuS O κ s m) * ‖P (ξ - nuS O κ s m)‖ₑ ^ (2 : ℝ) := by
  set A := 2 * (1 + κ ^ 2) ^ 2
  have hA : 0 < A := by positivity
  refine ⟨ENNReal.ofReal (A ^ (2 : ℝ)), ENNReal.ofReal_ne_top, fun O s hs0 hs c P ξ => ?_⟩
  set ν := nuS O κ s
  have hj0 : ∀ m : Fin 3 → ℤ, ENNReal.ofReal (jap2 m) ≠ 0 := fun m => by simpa using jap2_pos m
  have h1 : ‖∑' m, c m * P (ξ - ν m)‖ₑ ≤
      ∑' m, (ENNReal.ofReal (jap2 m) * ‖c m‖ₑ) * ((ENNReal.ofReal (jap2 m))⁻¹ * ‖P (ξ - ν m)‖ₑ) := by
    refine enorm_tsum_le_tsum_enorm.trans (le_of_eq (tsum_congr fun m => ?_))
    rw [enorm_mul]
    calc _ = (ENNReal.ofReal (jap2 m) * (ENNReal.ofReal (jap2 m))⁻¹) * (‖c m‖ₑ * ‖P (ξ - ν m)‖ₑ) := by
          rw [ENNReal.mul_inv_cancel (hj0 m) ENNReal.ofReal_ne_top, one_mul]
      _ = _ := by ring
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ((cs_tsum_sq _ _).trans ?_)
  have h2 : ∑' m, ((ENNReal.ofReal (jap2 m))⁻¹ * ‖P (ξ - ν m)‖ₑ) ^ (2 : ℝ) ≤
      ENNReal.ofReal (A ^ (2 : ℝ)) * ∑' m, Jw 2 (ν m) * ‖P (ξ - ν m)‖ₑ ^ (2 : ℝ) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    have hj := jap2_pos m
    have hw := wg_pos (ν m)
    rw [← ENNReal.ofReal_inv_of_pos hj, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    unfold Jw
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : wg (ν m) ≤ A * jap2 m := wg_nuS_le O hκ hs0 hs m
    rw [Real.inv_rpow hj.le, Real.rpow_neg hw.le, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.mul_rpow hA.le hj.le]
    exact Real.rpow_le_rpow hw.le h3 (by norm_num)
  calc _ ≤ Sw c * (ENNReal.ofReal (A ^ (2 : ℝ)) * ∑' m, Jw 2 (ν m) * ‖P (ξ - ν m)‖ₑ ^ (2 : ℝ)) :=
        mul_le_mul' le_rfl h2
    _ = _ := by ring

/-- Weighted norm of a convolution. -/
theorem Sw_conv : ∃ Ca : ℝ≥0∞, Ca ≠ ⊤ ∧ ∀ c1 c2 : (Fin 3 → ℤ) → ℂ,
    Sw (fun m => ∑' j, c1 j * c2 (m - j)) ≤ Ca * Sw c1 * Sw c2 := by
  refine ⟨4 * ENNReal.ofReal (4 ^ ((2 : ℝ) / 2)) ^ (2 : ℝ) *
    ∑' k : Fin 3 → ℤ, ENNReal.ofReal (jap2 k ^ (-(2 : ℝ))), ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) jsum_fin, fun c1 c2 => ?_⟩
  have h := sobolev_algebra (s := 2) (by norm_num) c1 c2
  simp only [Wt_two] at h
  exact h

theorem trunc_fun {k : ℝ} (hk : 0 < k) {D : Set E3} (hDm : MeasurableSet D) {R : ℝ} (hR : 0 < R)
    (hD : D ⊆ ball 0 R) {K : Set E3} (hK : IsCompact K) (hKD : K ⊆ D) {L : ℝ≥0∞} (hL : L ≠ ⊤)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ (T1 C : ℝ) (C' : ℝ≥0∞), 1 ≤ T1 ∧ 0 ≤ C ∧ C' ≠ ⊤ ∧ ∀ q1 q2 : E3 →ᵇ ℂ, Pot K L q1 → Pot K L q2 →
      ∀ (F T : ℝ), T1 ≤ T →
      (∀ x ∈ shl R, ∀ y ∈ shl R,
        ‖Wq k hDm hD q1 (embC x) (embC y) - Wq k hDm hD q2 (embC x) (embC y)‖ ≤ F) →
      ∫⁻ x, ‖q1 x - q2 x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C * Real.exp (C * T) * F ^ 2) +
        C' * ENNReal.ofReal (T ^ (-(2 * s))) *
          ∫⁻ η, ENNReal.ofReal (wg η ^ s) * ‖𝓕 (fun x => q1 x - q2 x) η‖ₑ ^ (2 : ℝ) := by
  classical
  obtain ⟨T0, C0, hT0, hC0, hmode⟩ := mode_bound hk hDm hR hD hK hKD hL
  have ha : (0 : ℝ) < R + 3 := by linarith
  haveI : Fact (0 < R + 3) := ⟨ha⟩
  set κ := 1 / (2 * (R + 3))
  have hκ : 0 < κ := by positivity
  obtain ⟨Cw, hCw, hrem⟩ := rem_cs hκ
  obtain ⟨Ca, hCa, hconv⟩ := Sw_conv
  obtain ⟨Cd, hCd, hdbl⟩ := sample_double hK hκ
  obtain ⟨Ct, hCt, hwt⟩ := sample_weight hK hκ hs
  have hpi := Real.pi_pos
  -- constants
  set κ3 := ENNReal.ofReal (κ ^ 3)
  have hκ3 : κ3 ≠ ⊤ := ENNReal.ofReal_ne_top
  set S0 := ENNReal.ofReal (C0 ^ 2)
  set X := κ3 * (4 * (Cw * Cd * (S0 + S0 + Ca * S0 * S0)))
  have hS0 : S0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hXt : X ≠ ⊤ := by
    refine ENNReal.mul_ne_top hκ3 (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hCw hCd) ?_))
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hS0, hS0⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hCa hS0) hS0⟩
  set T1 := max T0 (2 * X.toReal + 1)
  have hT1 : 1 ≤ T1 := hT0.trans (le_max_left _ _)
  set N1 := (1 + (1 / (2 * π * κ)) ^ 2) ^ 2
  set J := Js.toReal
  set A1 := 2 * (κ ^ 3 * (4 * (N1 * J * C0 ^ 2)))
  have hA1 : 0 ≤ A1 := by have : 0 ≤ J := ENNReal.toReal_nonneg; positivity
  set C := A1 + 2 * C0 + 4
  have hC : 0 ≤ C := by positivity
  set C' := 2 * (κ3 * (ENNReal.ofReal ((2 * π) ^ (2 * s)) * Ct))
  refine ⟨T1, C, C', hT1, hC, ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hκ3
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt)), fun q1 q2 h1 h2 F T hT hF => ?_⟩
  have hTT0 : T0 ≤ T := (le_max_left _ _).trans hT
  have hTx : 1 ≤ T := hT1.trans hT
  have hTp : 0 < T := by linarith
  set p : E3 → ℂ := fun x => q1 x - q2 x
  have hpA : Adm K p := by
    refine ⟨q1.continuous.sub q2.continuous, fun x hx => ?_, ?_⟩
    · simp only [p]; rw [h1.adm.supp x hx, h2.adm.supp x hx, sub_zero]
    · have e : 𝓕 p = fun ξ => 𝓕 (q1 : E3 → ℂ) ξ - 𝓕 (q2 : E3 → ℂ) ξ := by
        funext ξ
        rw [four_pw, four_pw, four_pw, ← integral_sub]
        · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [p]; ring
        · exact (h1.adm.int hK).bdd_mul (Complex.continuous_conj.comp (pwE_cont _)).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              show ‖(starRingEnd ℂ) (pwE ξ x)‖ ≤ 1
              rw [RCLike.norm_conj, pwE_norm])
        · exact (h2.adm.int hK).bdd_mul (Complex.continuous_conj.comp (pwE_cont _)).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              show ‖(starRingEnd ℂ) (pwE ξ x)‖ ≤ 1
              rw [RCLike.norm_conj, pwE_norm])
      rw [e]; exact h1.adm.four.sub h2.adm.four
  set P := 𝓕 p
  set I0 := ∫⁻ x, ‖p x‖ₑ ^ (2 : ℝ)
  have hI1 : ∫⁻ ξ, ‖P ξ‖ₑ ^ (2 : ℝ) = I0 := planch hpA hK
  have hI0t : I0 ≠ ⊤ := by
    have := (hpA.memLp hK).eLpNorm_lt_top
    rw [eLpNorm_two _ _ (hpA.memLp hK).aestronglyMeasurable] at this
    intro h
    have h' : ∫⁻ x, ‖p x‖ₑ ^ (2 : ℝ) = ⊤ := h
    rw [h'] at this
    simp at this
  set Ms := ∫⁻ η, ENNReal.ofReal (wg η ^ s) * ‖P η‖ₑ ^ (2 : ℝ)
  -- Parseval
  have hKb : ∀ x, x ∉ bx (R + 3) → p x = 0 := fun x hx => hpA.supp x fun h => hx fun i => by
    have h3 := mem_ball_zero_iff.mp (hD (hKD h))
    have h4 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    linarith
  have hpb : ∃ B, ∀ x, ‖p x‖ ≤ B := ⟨‖q1‖ + ‖q2‖, fun x => (norm_sub_le _ _).trans
    (add_le_add (q1.norm_coe_le_norm x) (q2.norm_coe_le_norm x))⟩
  have hpars : κ3 * ∑' ℓ : Fin 3 → ℤ, ‖P (κ • zv ℓ)‖ₑ ^ (2 : ℝ) = I0 :=
    box_parseval (a := R + 3) hpA.cont hpb hKb
  -- the choice
  set G : Set (Fin 3 → ℤ) := {ℓ | ‖(2 * π) • (κ • zv ℓ)‖ ≤ T}
  set Bd := C0 * Real.exp (C0 * T) * F
  have hF0 : 0 ≤ F := by
    have hne : (shl R).Nonempty := ⟨(R + 3 / 2) • ee, by
      have hn : ‖(R + 3 / 2) • ee‖ = R + 3 / 2 := by
        rw [norm_smul, ee_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      constructor
      · rw [mem_closedBall_zero_iff, hn]; linarith
      · rw [mem_ball_zero_iff, hn]; linarith⟩
    obtain ⟨x, hx⟩ := hne
    exact (norm_nonneg _).trans (hF x hx x hx)
  have hBd : 0 ≤ Bd := by positivity
  have hch : ∀ ℓ : Fin 3 → ℤ, ∃ (O : E3 ≃ₗᵢ[ℝ] E3), ℓ ∈ G → ‖P (κ • zv ℓ)‖ₑ ^ (2 : ℝ) ≤
      4 * (ENNReal.ofReal (Bd ^ 2) + Cw * (S0 + S0) * ENNReal.ofReal (1 / T ^ 2) *
          (∑' m, Jw 2 (nuS O κ (κ / 2) m) * ‖P (κ • zv ℓ - nuS O κ (κ / 2) m)‖ₑ ^ (2 : ℝ)) +
        Cw * (Ca * S0 * S0) * ENNReal.ofReal (1 / T ^ 2) *
          (∑' m, Jw 2 (nuS O κ κ m) * ‖P (κ • zv ℓ - nuS O κ κ m)‖ₑ ^ (2 : ℝ))) := by
    intro ℓ
    by_cases hℓ : ℓ ∈ G
    swap
    · exact ⟨LinearIsometryEquiv.refl ℝ E3, fun h => absurd h hℓ⟩
    obtain ⟨O, c1, c2, S1, S2, hb⟩ := hmode q1 q2 h1 h2 F T hTT0 hF (κ • zv ℓ) hℓ
    refine ⟨O, fun _ => ?_⟩
    set a1 := ∑' m, c1 m * P (κ • zv ℓ - nuS O κ (κ / 2) m)
    set a2 := ∑' m, c2 m * P (κ • zv ℓ - nuS O κ (κ / 2) m)
    set a3 := ∑' m, (∑' j, c1 j * c2 (m - j)) * P (κ • zv ℓ - nuS O κ κ m)
    set E := P (κ • zv ℓ) + a1 + a2 + a3
    have hE : ‖E‖ ≤ Bd := hb
    have e1 : P (κ • zv ℓ) = E - a1 - a2 - a3 := by simp only [E]; ring
    have t1 : ‖P (κ • zv ℓ)‖ₑ ≤ ‖E‖ₑ + ‖a1‖ₑ + ‖a2‖ₑ + ‖a3‖ₑ := by
      rw [e1]
      refine (enorm_sub_le).trans (add_le_add ((enorm_sub_le).trans (add_le_add enorm_sub_le le_rfl)) le_rfl)
    have hST : ENNReal.ofReal ((C0 / T) ^ 2) = S0 * ENNReal.ofReal (1 / T ^ 2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; rw [div_pow]; ring
    rw [hST] at S1 S2
    have r1 := hrem O (κ / 2) (by positivity) (by linarith) c1 P (κ • zv ℓ)
    have r2 := hrem O (κ / 2) (by positivity) (by linarith) c2 P (κ • zv ℓ)
    have r3 := hrem O κ hκ.le le_rfl (fun m => ∑' j, c1 j * c2 (m - j)) P (κ • zv ℓ)
    set Z1 := ∑' m, Jw 2 (nuS O κ (κ / 2) m) * ‖P (κ • zv ℓ - nuS O κ (κ / 2) m)‖ₑ ^ (2 : ℝ)
    set Z2 := ∑' m, Jw 2 (nuS O κ κ m) * ‖P (κ • zv ℓ - nuS O κ κ m)‖ₑ ^ (2 : ℝ)
    set τ := ENNReal.ofReal (1 / T ^ 2)
    have hτ : τ ≤ 1 := by
      rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_one (by positivity)]; exact one_le_pow₀ hTx
    have hS3 : Sw (fun m => ∑' j, c1 j * c2 (m - j)) ≤ Ca * S0 * S0 * τ := by
      refine (hconv c1 c2).trans ?_
      calc Ca * Sw c1 * Sw c2 ≤ Ca * (S0 * τ) * (S0 * τ) := by gcongr
        _ = Ca * S0 * S0 * τ * τ := by ring
        _ ≤ Ca * S0 * S0 * τ * 1 := by gcongr
        _ = _ := mul_one _
    have hE2 : ‖E‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (Bd ^ 2) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hE 2)
    refine (ENNReal.rpow_le_rpow t1 (by norm_num)).trans ((sq_add4 _ _ _ _).trans ?_)
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ ENNReal.ofReal (Bd ^ 2) + Cw * (S0 * τ) * Z1 + Cw * (S0 * τ) * Z1 + Cw * (Ca * S0 * S0 * τ) * Z2 := by
          refine add_le_add (add_le_add (add_le_add hE2 (r1.trans ?_)) (r2.trans ?_)) (r3.trans ?_)
          · gcongr
          · gcongr
          · gcongr
      _ = _ := by ring
  choose O hO using hch
  -- good frequencies
  set τ := ENNReal.ofReal (1 / T ^ 2)
  set Z1 : (Fin 3 → ℤ) → ℝ≥0∞ := fun ℓ =>
    ∑' m, Jw 2 (nuS (O ℓ) κ (κ / 2) m) * ‖P (κ • zv ℓ - nuS (O ℓ) κ (κ / 2) m)‖ₑ ^ (2 : ℝ)
  set Z2 : (Fin 3 → ℤ) → ℝ≥0∞ := fun ℓ =>
    ∑' m, Jw 2 (nuS (O ℓ) κ κ m) * ‖P (κ • zv ℓ - nuS (O ℓ) κ κ m)‖ₑ ^ (2 : ℝ)
  have hZ1 : ∑' ℓ, Z1 ℓ ≤ Cd * I0 := by rw [← hI1]; exact hdbl p hpA O ((κ / 2) • ee)
  have hZ2 : ∑' ℓ, Z2 ℓ ≤ Cd * I0 := by rw [← hI1]; exact hdbl p hpA O (κ • ee)
  set g : (Fin 3 → ℤ) → ℝ≥0∞ := G.indicator fun _ => 1
  have hgsum : ∑' ℓ, g ℓ ≤ ENNReal.ofReal (N1 * J * T ^ 4) := by
    have hw : ∀ ℓ, g ℓ ≤ ENNReal.ofReal (N1 * T ^ 4) * (ENNReal.ofReal (jap2 ℓ))⁻¹ ^ (2 : ℝ) := by
      intro ℓ
      by_cases hℓ : ℓ ∈ G
      · simp only [g, indicator_of_mem hℓ]
        have hj := jap2_pos ℓ
        rw [← ENNReal.ofReal_inv_of_pos hj, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_two, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        have h5 : ‖(2 * π) • (κ • zv ℓ)‖ = 2 * π * κ * ‖zv ℓ‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hκ,
            abs_of_pos (by positivity : 0 < 2 * π)]; ring
        have h6 : 2 * π * κ * ‖zv ℓ‖ ≤ T := by rw [← h5]; exact hℓ
        have h7 : ‖zv ℓ‖ ≤ 1 / (2 * π * κ) * T := by
          rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
        have h8 : jap2 ℓ ≤ (1 + (1 / (2 * π * κ)) ^ 2) * T ^ 2 := by
          rw [← wg_zv]; unfold wg
          have h9 := pow_le_pow_left₀ (norm_nonneg _) h7 2
          rw [mul_pow] at h9
          nlinarith [one_le_pow₀ hTx (n := 2)]
        calc jap2 ℓ ^ 2 ≤ ((1 + (1 / (2 * π * κ)) ^ 2) * T ^ 2) ^ 2 := pow_le_pow_left₀ hj.le h8 2
          _ = N1 * T ^ 4 := by simp only [N1]; ring
      · simp only [g, indicator_of_notMem hℓ]; exact zero_le
    refine (ENNReal.tsum_le_tsum hw).trans ?_
    rw [ENNReal.tsum_mul_left]
    have : ∑' ℓ : Fin 3 → ℤ, (ENNReal.ofReal (jap2 ℓ))⁻¹ ^ (2 : ℝ) = ENNReal.ofReal J :=
      (ENNReal.ofReal_toReal Js_fin).symm
    rw [this, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- term by term
  have hterm : ∀ ℓ, ‖P (κ • zv ℓ)‖ₑ ^ (2 : ℝ) ≤
      4 * (g ℓ * ENNReal.ofReal (Bd ^ 2) + Cw * (S0 + S0) * τ * Z1 ℓ + Cw * (Ca * S0 * S0) * τ * Z2 ℓ) +
      ENNReal.ofReal ((2 * π) ^ (2 * s) * T ^ (-(2 * s))) *
        (ENNReal.ofReal (wg (κ • zv ℓ) ^ s) * ‖P (κ • zv ℓ)‖ₑ ^ (2 : ℝ)) := by
    intro ℓ
    by_cases hℓ : ℓ ∈ G
    · have : g ℓ = 1 := by simp only [g, indicator_of_mem hℓ]
      rw [this, one_mul]
      exact (hO ℓ hℓ).trans le_self_add
    · refine le_trans ?_ le_add_self
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine le_mul_of_one_le_left zero_le ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : T < 2 * π * ‖κ • zv ℓ‖ := by
        have := not_le.mp (show ¬ ‖(2 * π) • (κ • zv ℓ)‖ ≤ T from hℓ)
        rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * π)] at this
      have h6 : T ^ (2 : ℝ) ≤ (2 * π) ^ (2 : ℝ) * wg (κ • zv ℓ) := by
        have h7 := pow_le_pow_left₀ hTp.le h5.le 2
        rw [mul_pow] at h7
        rw [Real.rpow_two, Real.rpow_two]; unfold wg; nlinarith [sq_nonneg (2 * π)]
      have hw := wg_pos (κ • zv ℓ)
      have h8 := Real.rpow_le_rpow (by positivity) h6 hs
      rw [Real.mul_rpow (by positivity) hw.le, ← Real.rpow_mul hTp.le, ← Real.rpow_mul (by positivity)] at h8
      rw [Real.rpow_neg hTp.le]
      have hTs : 0 < T ^ (2 * s) := by positivity
      calc (1 : ℝ) = T ^ (2 * s) * (T ^ (2 * s))⁻¹ := (mul_inv_cancel₀ hTs.ne').symm
        _ ≤ ((2 * π) ^ (2 * s) * wg (κ • zv ℓ) ^ s) * (T ^ (2 * s))⁻¹ :=
            mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = _ := by ring
  -- summation
  have hwt0 : ∑' ℓ : Fin 3 → ℤ, ENNReal.ofReal (wg (κ • zv ℓ) ^ s) * ‖P (κ • zv ℓ)‖ₑ ^ (2 : ℝ) ≤ Ct * Ms := by
    have h3 := hwt p hpA (LinearIsometryEquiv.refl ℝ E3) 0
    have e3 : ∀ ℓ, (LinearIsometryEquiv.refl ℝ E3) (κ • zv ℓ + 0) = κ • zv ℓ := fun ℓ => by simp
    simp only [e3] at h3
    exact h3
  have hsum : ∑' ℓ : Fin 3 → ℤ, ‖P (κ • zv ℓ)‖ₑ ^ (2 : ℝ) ≤
      4 * (ENNReal.ofReal (N1 * J * T ^ 4) * ENNReal.ofReal (Bd ^ 2) + Cw * (S0 + S0) * τ * (Cd * I0) +
        Cw * (Ca * S0 * S0) * τ * (Cd * I0)) +
      ENNReal.ofReal ((2 * π) ^ (2 * s) * T ^ (-(2 * s))) * (Ct * Ms) := by
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    gcongr
  -- absorption
  set W := κ3 * (4 * (ENNReal.ofReal (N1 * J * T ^ 4) * ENNReal.ofReal (Bd ^ 2))) +
    κ3 * (ENNReal.ofReal ((2 * π) ^ (2 * s) * T ^ (-(2 * s))) * (Ct * Ms))
  have hI : I0 ≤ W + X * τ * I0 := by
    conv_lhs => rw [← hpars]
    refine (mul_le_mul' le_rfl hsum).trans (le_of_eq ?_)
    simp only [W, X]; ring
  have hXτ : X * τ ≤ ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_toReal hXt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : 2 * X.toReal + 1 ≤ T := (le_max_right _ _).trans hT
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [ENNReal.toReal_nonneg (a := X)]
  have hI2 : I0 ≤ 2 * W := by
    have h5 : I0 ≤ W + ENNReal.ofReal (1 / 2) * I0 := hI.trans (by gcongr)
    have h6 : ENNReal.ofReal (1 / 2) * I0 + ENNReal.ofReal (1 / 2) * I0 = I0 := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have h7 : ENNReal.ofReal (1 / 2) * I0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI0t
    have h8 : ENNReal.ofReal (1 / 2) * I0 ≤ W := by
      have : ENNReal.ofReal (1 / 2) * I0 + ENNReal.ofReal (1 / 2) * I0 ≤ W + ENNReal.ofReal (1 / 2) * I0 := by
        rw [h6]; exact h5
      exact (ENNReal.add_le_add_iff_right h7).mp this
    calc I0 = ENNReal.ofReal (1 / 2) * I0 + ENNReal.ofReal (1 / 2) * I0 := h6.symm
      _ ≤ W + W := add_le_add h8 h8
      _ = 2 * W := by ring
  refine hI2.trans ?_
  simp only [W]
  rw [mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · have e4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
    rw [e4, e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : T ^ 4 ≤ Real.exp (4 * T) := by
      have := Real.add_one_le_exp T
      calc T ^ 4 ≤ Real.exp T ^ 4 := pow_le_pow_left₀ hTp.le (by linarith) 4
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    have h6 : Bd ^ 2 = C0 ^ 2 * Real.exp (2 * C0 * T) * F ^ 2 := by
      simp only [Bd]; rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 3; push_cast; ring
    rw [h6]
    calc _ = A1 * (T ^ 4 * Real.exp (2 * C0 * T)) * F ^ 2 := by simp only [A1]; ring
      _ ≤ C * (Real.exp (4 * T) * Real.exp (2 * C0 * T)) * F ^ 2 := by
          gcongr; simp only [C]; linarith
      _ ≤ _ := by
          rw [← Real.exp_add]
          gcongr
          simp only [C]; nlinarith
  · rw [ENNReal.ofReal_mul (by positivity)]
    simp only [C']; ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.trunc_fun
