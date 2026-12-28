import PaperVerify.IM8CyDir
import PaperVerify.IM8NoDrop
import PaperVerify.IM8CylBall

/-!
# lem:cyl: the common cylinder

`𝒱(t,p) = Vol(K_t + em p)`. Difference from the paper: instead of comparing the suprema `V_*(t)` at different
times, take the supremum `W` over all of `[0,1] × 𝔹`. Starting from `𝒱(t₀,p₀) ≥ 0.99W`, move `Y` to `0`, move `x`
to any point of the small ball, and integrate in time, each step losing `≤ W/20`;
since `V_*(t) ≤ W`, (dual) only needs `𝒱 ≥ W/2`.
-/

open MeasureTheory Metric Set Matrix Filter Topology

namespace PaperVerify.IM8

theorem nodrop2 {g : ℝ → ℝ} {W a : ℝ} (ha : 0 ≤ a) (h : ∀ u ∈ Icc (0 : ℝ) 1, ∃ d, HasDerivAt g d u ∧ (W / 2 ≤ g u → |d| ≤ a)) (h0 : W / 2 < g 0 - a) :
    ∀ u ∈ Icc (0 : ℝ) 1, g 0 - a ≤ g u := by
  have key := no_drop (f := g) (V := fun _ => W) (α := 1) (A := a) (B := W) (by linarith) (fun u hu => by
      obtain ⟨d, hd, -⟩ := h u hu; exact hd.continuousAt.continuousWithinAt) (fun _ _ => le_rfl) (fun s t hs hst ht hb => by
      have a1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := g) (C := a) (s := Icc s t) (x := s) (y := t)
        (fun x hx => by obtain ⟨d, hd, -⟩ := h x ⟨hs.trans hx.1, hx.2.trans ht⟩; exact hd.differentiableAt)
        (fun x hx => by obtain ⟨d, hd, hd2⟩ := h x ⟨hs.trans hx.1, hx.2.trans ht⟩; rw [hd.deriv]; exact hd2 (hb x hx)) (convex_Icc _ _) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ t - s)] at a1
      have := (abs_le.mp a1).1
      linarith) (by linarith)
  intro u hu
  have h1 := (key u hu).1
  have : a * u ≤ a * 1 := mul_le_mul_of_nonneg_left hu.2 ha
  linarith

namespace FM
variable (F : FM) {s : ℝ} (hs : 3 / 2 < s)

set_option maxHeartbeats 1000000 in
/-- **lem:cyl**. -/
theorem lem_cyl {CM c₀ : ℝ} (hCM : 0 ≤ CM) (hc : 0 ≤ c₀) (hc4 : c₀ ≤ 4) : ∃ (C : ℝ) (n₀ : ℕ), 1 ≤ C ∧ ∀ n ≥ n₀, ∀ k ≤ 2 * n ^ 4,
    ∀ (M : Fin k → Matrix (WI n) (WI n) ℂ), (∀ j a b, ‖M j a b‖ ≤ CM) → ∀ (AR Ab : Set E3) (β lam : ℝ), 0 ≤ β → β ≤ 1 →
      lam = Real.exp (-(c₀ * n / 4)) → ∀ (Kt Kt' : ℝ → XR F.R →L[ℂ] XR F.R) (Rv Rx RY r Bt BY : ℝ),
      (∀ t ∈ Icc (0 : ℝ) 1, (‖Kt t‖ + Cs s * Rv + Cs s * Rx + RY) * F.CG ≤ 1 / 4) → (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Kt (Kt' t) t ∧ ‖Kt' t‖ ≤ 1) →
      0 ≤ Rv → 0 < Rx → Rx ≤ 1 / 2 → 0 < RY → RY ≤ 1 / 2 → 0 ≤ r → r ≤ Rx / 2 → Real.exp (-n) ≤ Bt → Real.exp (-n) ≤ BY →
      C * (n : ℝ) ^ 84 * (Rx⁻¹ + β * RY⁻¹) * BY ≤ 1 / 20 → C * (n : ℝ) ^ 84 * (Rx⁻¹ + β * RY⁻¹) * Bt ≤ 1 / 20 → C * (n : ℝ) ^ 40 * Rx⁻¹ * r ≤ 1 / 20 →
      ∀ V : ℝ → Psp s AR Ab n → ℝ, (V = fun t p => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt t + F.emP n hs AR Ab p)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ Bset n AR Ab Rv Rx RY, sSup (V t '' Bset n AR Ab Rv Rx RY) ≤ 4 * V t p → ∀ c : Fin k → ℝ,
        |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) (Kt t + F.emP n hs AR Ab p) (Kt' t))).re| ≤
          Bt * ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt t + F.emP n hs AR Ab p) j‖ ∧
        ∀ Y : SymF n, ‖Y‖ ≤ RY → |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) (Kt t + F.emP n hs AR Ab p) (F.hYh n Y))).re| ≤
          BY * ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt t + F.emP n hs AR Ab p) j‖) →
      ∃ (v : shell s AR) (xb : shell s Ab), ‖v‖ ≤ Rv ∧ ‖xb‖ + r ≤ Rx ∧ ∀ x : shell s Ab, ‖x - xb‖ ≤ r → ∀ t ∈ Icc (0 : ℝ) 1,
        (WithLp.toLp 2 (v, WithLp.toLp 2 (x, 0)) : Psp s AR Ab n) ∈ Bset n AR Ab Rv Rx RY ∧
          sSup (V t '' Bset n AR Ab Rv Rx RY) ≤ 2 * V t (WithLp.toLp 2 (v, WithLp.toLp 2 (x, 0))) := by
  classical
  haveI := F.XR_nontrivial
  have hCs := Cs_nonneg s
  obtain ⟨C₁, n₁, hC1, H₁⟩ := F.x_deriv hs hCM hc
  obtain ⟨C₂, n₂, hC2, H₂⟩ := F.dir_bd hs hCM hc hc4
  refine ⟨6 * C₁ + C₂, max (max n₁ n₂) 1, by linarith, fun n hn k hk M hM AR Ab β lam hβ0 hβ1 hlam Kt Kt' Rv Rx RY r Bt BY hsm hKt hRv hRx hRx1 hRY hRY1 hr hr2 hBt hBY N1 N2 N3 V hV hdual => ?_⟩
  have hn1' : 1 ≤ n := (le_max_right _ _).trans hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
  have hl0 : 0 < lam := by rw [hlam]; exact Real.exp_pos _
  have hl1 : lam ≤ 1 := by
    rw [hlam, Real.exp_le_one_iff]
    have : 0 ≤ c₀ * n / 4 := by positivity
    linarith
  obtain ⟨S, hS⟩ : ∃ S : Set (Psp s AR Ab n), S = Bset n AR Ab Rv Rx RY := ⟨_, rfl⟩
  rw [← hS] at hdual ⊢
  obtain ⟨Bd, hBd⟩ := F.Vol_bdd (c₀ := c₀) hs hCM hn1' hM AR Ab hβ0 hβ1 hl0 hl1
  have hVb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ S, V t p ≤ Bd := fun t ht p hp => by rw [hV]; exact hBd _ Rv Rx RY (hsm t ht) p (by rw [← hS]; exact hp)
  have hVp : ∀ t p, 0 < V t p := fun t p => by rw [hV]; exact (pow_pos hl0 k).trans_le (Vol_ge _ _ _ hl0 _)
  obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ, Z = {y | ∃ t ∈ Icc (0 : ℝ) 1, ∃ p ∈ S, y = V t p} := ⟨_, rfl⟩
  have h0S : (0 : Psp s AR Ab n) ∈ S := by
    rw [hS]; refine ⟨?_, ?_, ?_⟩
    · change ‖(0 : shell s AR)‖ ≤ Rv; rw [norm_zero]; exact hRv
    · change ‖(0 : shell s Ab)‖ ≤ Rx; rw [norm_zero]; exact hRx.le
    · change ‖(0 : SymF n)‖ ≤ RY; rw [norm_zero]; exact hRY.le
  have hZne : Z.Nonempty := ⟨V 0 0, by rw [hZ]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, h0S, rfl⟩⟩
  have hZb : BddAbove Z := ⟨Bd, by rw [hZ]; rintro _ ⟨t, ht, p, hp, rfl⟩; exact hVb t ht p hp⟩
  obtain ⟨W, hW⟩ : ∃ W, W = sSup Z := ⟨_, rfl⟩
  have hVW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ S, V t p ≤ W := fun t ht p hp => by rw [hW]; exact le_csSup hZb (by rw [hZ]; exact ⟨t, ht, p, hp, rfl⟩)
  have hW0 : 0 < W := (hVp 0 0).trans_le (hVW 0 ⟨le_rfl, zero_le_one⟩ 0 h0S)
  have hVsW : ∀ t ∈ Icc (0 : ℝ) 1, sSup (V t '' S) ≤ W := fun t ht => csSup_le ⟨_, 0, h0S, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hVW t ht p hp)
  have hVs0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ sSup (V t '' S) := fun t ht => (hVp t 0).le.trans (le_csSup ⟨Bd, by rintro _ ⟨p, hp, rfl⟩; exact hVb t ht p hp⟩ ⟨0, h0S, rfl⟩)
  obtain ⟨y, hyZ, hy⟩ := exists_lt_of_lt_csSup hZne (show 0.99 * W < sSup Z by rw [← hW]; linarith)
  rw [hZ] at hyZ
  obtain ⟨t₀, ht₀, p₀, hp₀, rfl⟩ := hyZ
  -- directional derivative
  have dirB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ S, W / 2 ≤ V t p → ∀ (D : XR F.R →L[ℂ] XR F.R) (B : ℝ), ‖D‖ ≤ 1 → Real.exp (-n) ≤ B →
      (∀ p ∈ S, sSup (V t '' S) ≤ 4 * V t p → ∀ c : Fin k → ℝ, |∑ j, c j * (F.LamM n (M j) (dTn (F.Gn n) (Kt t + F.emP n hs AR Ab p) D)).re| ≤
          B * ‖∑ j, c j • Acol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam (Kt t + F.emP n hs AR Ab p) j‖) →
      (6 * C₁ + C₂) * (n : ℝ) ^ 84 * (Rx⁻¹ + β * RY⁻¹) * B ≤ 1 / 20 →
      |fderiv ℝ (fun K => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K) (Kt t + F.emP n hs AR Ab p) D| ≤ W / 20 := by
    intro t ht p hp hVt D B hD hB hd hN
    have h1 := H₂ n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) k hk M hM AR Ab β lam hβ0 hβ1 hlam (Kt t) Rv Rx RY (hsm t ht) hRx hRx1 hRY hRY1 (V t) (sSup (V t '' S)) (by rw [hV]) (by rw [hS])
      D B hD hB (by rw [← hS]; exact hd) p (by rw [← hS]; exact hp) (by have := hVsW t ht; linarith)
    refine h1.trans ?_
    have hB0 : 0 < B := (Real.exp_pos _).trans_le hB
    have hx : 0 < Rx⁻¹ := inv_pos.mpr hRx
    have hy : 0 < RY⁻¹ := inv_pos.mpr hRY
    have h2 : C₂ * (n : ℝ) ^ 84 * (Rx⁻¹ + β * RY⁻¹) * B ≤ 1 / 20 := by
      refine le_trans ?_ hN; gcongr; linarith
    calc _ ≤ 1 / 20 * W := mul_le_mul h2 (hVsW t ht) (hVs0 t ht) (by norm_num)
      _ = _ := by ring
  have hVd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ S, DifferentiableAt ℝ (fun K => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K) (Kt t + F.emP n hs AR Ab p) := fun t ht p hp =>
    Vol_diff ((F.small_on n hs (hsm t ht) p (by rw [← hS]; exact hp)).trans (by norm_num)) _ _ hl0
  -- first step: `Y → 0`
  obtain ⟨v, hv⟩ : ∃ v, v = p₀.fst := ⟨_, rfl⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = p₀.snd.fst := ⟨_, rfl⟩
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀, Y₀ = p₀.snd.snd := ⟨_, rfl⟩
  have hp₀' := hp₀
  rw [hS] at hp₀'
  obtain ⟨b1, b2, b3⟩ := hp₀'
  rw [← hv] at b1
  rw [← hx₀] at b2
  rw [← hY₀] at b3
  have hpe : p₀ = WithLp.toLp 2 (v, WithLp.toLp 2 (x₀, Y₀)) := by rw [hv, hx₀, hY₀]; rfl
  obtain ⟨pt, hpt⟩ : ∃ pt : shell s Ab → SymF n → Psp s AR Ab n, pt = fun x Y => WithLp.toLp 2 (v, WithLp.toLp 2 (x, Y)) := ⟨_, rfl⟩
  have hptS : ∀ x Y, ‖x‖ ≤ Rx → ‖Y‖ ≤ RY → pt x Y ∈ S := fun x Y h1 h2 => by rw [hS, hpt]; exact ⟨b1, h1, h2⟩
  have hem : ∀ x Y, F.emP n hs AR Ab (pt x Y) = mulS hs F.R AR v + (mulS hs F.R Ab x + (1 : ℝ) • F.hYh n Y) := fun x Y => by rw [hpt]; rfl
  have step1 : W / 2 + 0.44 * W ≤ V t₀ (pt x₀ 0) := by
    have hl : ∀ u ∈ Icc (0 : ℝ) 1, ‖(1 - u) • Y₀‖ ≤ RY := fun u hu => by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hu.2])]
      calc (1 - u) * ‖Y₀‖ ≤ 1 * ‖Y₀‖ := by gcongr; linarith [hu.1]
        _ ≤ RY := by rw [one_mul]; exact b3
    have h1 := nodrop2 (g := fun u : ℝ => V t₀ (pt x₀ ((1 - u) • Y₀))) (W := W) (a := W / 20) (by positivity) (fun u hu => by
      have hq := hptS x₀ _ b2 (hl u hu)
      refine ⟨fderiv ℝ (fun K => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K) (Kt t₀ + F.emP n hs AR Ab (pt x₀ ((1 - u) • Y₀))) (F.hYh n (-Y₀)), ?_, fun hh => ?_⟩
      · have a1 : HasDerivAt (fun u : ℝ => Kt t₀ + F.emP n hs AR Ab (pt x₀ ((1 - u) • Y₀))) (F.hYh n (-Y₀)) u := by
          have e1 : (fun u : ℝ => Kt t₀ + F.emP n hs AR Ab (pt x₀ ((1 - u) • Y₀))) = fun u : ℝ => (Kt t₀ + (mulS hs F.R AR v + (mulS hs F.R Ab x₀ + F.hYh n Y₀))) + u • F.hYh n (-Y₀) := by
            funext u; rw [hem, show F.hYh n ((1 - u) • Y₀) = (1 - u) • F.hYh n Y₀ from map_smul _ _ _, show F.hYh n (-Y₀) = -F.hYh n Y₀ from map_neg _ _]
            module
          rw [e1]
          have := ((hasDerivAt_id u).smul_const (F.hYh n (-Y₀))).const_add (Kt t₀ + (mulS hs F.R AR v + (mulS hs F.R Ab x₀ + F.hYh n Y₀)))
          simpa using this
        have a2 := (hVd t₀ ht₀ _ hq).hasFDerivAt.comp_hasDerivAt u a1
        rw [hV]; exact a2
      · refine dirB t₀ ht₀ _ hq hh _ BY ?_ hBY (fun p hp h4 c => (hdual t₀ ht₀ p hp h4 c).2 (-Y₀) (by rw [norm_neg]; exact b3)) N1
        have := (F.hYh n).le_of_opNorm_le (F.hYh_norm n) (-Y₀)
        rw [one_mul, norm_neg] at this
        linarith) (by
      (try dsimp only); rw [show ((1 : ℝ) - 0) • Y₀ = Y₀ by module, hpt]; (try dsimp only); rw [← hpe]; linarith) 1 ⟨zero_le_one, le_rfl⟩
    try dsimp only at h1
    rw [show ((1 : ℝ) - 0) • Y₀ = Y₀ by module, show ((1 : ℝ) - 1) • Y₀ = 0 by module] at h1
    have h2 : pt x₀ Y₀ = p₀ := by rw [hpt]; exact hpe.symm
    rw [h2] at h1
    linarith
  -- second step: move `x` into the small ball
  obtain ⟨xb, hxb⟩ : ∃ xb, xb = (1 - 2 * r / Rx) • x₀ := ⟨_, rfl⟩
  have hball : ∀ x : shell s Ab, ‖x - xb‖ ≤ r → ‖x‖ ≤ Rx - r ∧ ‖x - x₀‖ ≤ 3 * r := by
    intro x hx
    have := cyl_ball hRx b2 hr hr2 hx
    rw [← hxb, add_sub_cancel] at this; exact this
  have step2 : ∀ x : shell s Ab, ‖x - xb‖ ≤ r → W / 2 + 0.39 * W ≤ V t₀ (pt x 0) := by
    intro x hx
    obtain ⟨c1, c2⟩ := hball x hx
    have hl : ∀ u ∈ Icc (0 : ℝ) 1, ‖x₀ + u • (x - x₀)‖ ≤ Rx := fun u hu => by
      have e : x₀ + u • (x - x₀) = (1 - u) • x₀ + u • x := by module
      rw [e]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu.1, Real.norm_of_nonneg (by linarith [hu.2] : 0 ≤ 1 - u)]
      calc _ ≤ (1 - u) * Rx + u * Rx := add_le_add (mul_le_mul_of_nonneg_left b2 (by linarith [hu.2])) (mul_le_mul_of_nonneg_left (c1.trans (by linarith)) hu.1)
        _ = Rx := by ring
    obtain ⟨-, -, hx1⟩ := H₁ n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) k hk M hM AR Ab β lam hβ0 hβ1 hlam (Kt t₀) Rv Rx RY (hsm t₀ ht₀) (V t₀) (sSup (V t₀ '' S)) (by rw [hV]) (by rw [hS])
    have h1 := nodrop2 (g := fun u : ℝ => V t₀ (pt (x₀ + u • (x - x₀)) 0)) (W := W) (a := W / 20) (by positivity) (fun u hu => by
      have hq := hptS _ 0 (hl u hu) (by rw [norm_zero]; exact hRY.le)
      obtain ⟨-, hd, hf⟩ := hx1 _ (by rw [← hS]; exact hq)
      refine ⟨fderiv ℝ (V t₀) (pt (x₀ + u • (x - x₀)) 0) (ir _ _ (il _ _ (x - x₀))), ?_, fun _ => ?_⟩
      · have a1 : HasDerivAt (fun u : ℝ => pt (x₀ + u • (x - x₀)) 0) (ir _ _ (il _ _ (x - x₀))) u := by
          have e1 : (fun u : ℝ => pt (x₀ + u • (x - x₀)) 0) = fun u : ℝ => pt x₀ 0 + u • (ir (shell s AR) (Xsp s Ab n) (il (shell s Ab) (SymF n) (x - x₀))) := by
            funext u; rw [hpt, ← map_smul, ← map_smul, il_ap, ir_ap]; try dsimp only
            rw [← WithLp.toLp_add, Prod.mk_add_mk, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, add_zero]
          rw [e1]
          have := ((hasDerivAt_id u).smul_const (ir (shell s AR) (Xsp s Ab n) (il (shell s Ab) (SymF n) (x - x₀)))).const_add (pt x₀ 0)
          simpa using this
        exact hd.hasFDerivAt.comp_hasDerivAt u a1
      · refine (hf hRx hRx1 (x - x₀)).trans ?_
        have a1 := hVsW t₀ ht₀
        have a2 := hVs0 t₀ ht₀
        have hx : 0 < Rx⁻¹ := inv_pos.mpr hRx
        have a3 : 6 * C₁ * (n : ℝ) ^ 40 * Rx⁻¹ * r ≤ 1 / 20 := by refine le_trans ?_ N3; gcongr; linarith
        calc _ ≤ 2 * (C₁ * (n : ℝ) ^ 40 * W) / Rx * (3 * r) := by gcongr
          _ = (6 * C₁ * (n : ℝ) ^ 40 * Rx⁻¹ * r) * W := by rw [div_eq_mul_inv]; ring
          _ ≤ 1 / 20 * W := by gcongr
          _ = _ := by ring) (by (try dsimp only); rw [show x₀ + (0 : ℝ) • (x - x₀) = x₀ by module]; linarith) 1 ⟨zero_le_one, le_rfl⟩
    try dsimp only at h1
    rw [show x₀ + (0 : ℝ) • (x - x₀) = x₀ by module, show x₀ + (1 : ℝ) • (x - x₀) = x by module] at h1
    linarith
  -- third step: time
  have step3 : ∀ x : shell s Ab, ‖x - xb‖ ≤ r → ∀ t ∈ Icc (0 : ℝ) 1, W / 2 ≤ V t (pt x 0) := by
    intro x hx t ht
    have hq := hptS x 0 ((hball x hx).1.trans (by linarith)) (by rw [norm_zero]; exact hRY.le)
    have hl : ∀ u ∈ Icc (0 : ℝ) 1, t₀ + u * (t - t₀) ∈ Icc (0 : ℝ) 1 := fun u hu => by
      have e : t₀ + u * (t - t₀) = (1 - u) * t₀ + u * t := by ring
      have h1 : 0 ≤ 1 - u := by linarith [hu.2]
      rw [e]
      constructor
      · have := mul_nonneg h1 ht₀.1; have := mul_nonneg hu.1 ht.1; linarith
      · have := mul_le_mul_of_nonneg_left ht₀.2 h1; have := mul_le_mul_of_nonneg_left ht.2 hu.1; linarith
    have htt : |t - t₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    have h1 := nodrop2 (g := fun u : ℝ => V (t₀ + u * (t - t₀)) (pt x 0)) (W := W) (a := W / 20) (by positivity) (fun u hu => by
      obtain ⟨k1, k2⟩ := hKt _ (hl u hu)
      refine ⟨(t - t₀) * fderiv ℝ (fun K => Vol (F.Gn n) (fun j => F.LamM n (M j)) (F.kap n hs β Ab) lam K) (Kt (t₀ + u * (t - t₀)) + F.emP n hs AR Ab (pt x 0)) (Kt' (t₀ + u * (t - t₀))), ?_, fun hh => ?_⟩
      · have a0 : HasDerivAt (fun u : ℝ => t₀ + u * (t - t₀)) (t - t₀) u := by
          have := ((hasDerivAt_id u).mul_const (t - t₀)).const_add t₀
          simpa using this
        have a1 : HasDerivAt (fun u : ℝ => Kt (t₀ + u * (t - t₀)) + F.emP n hs AR Ab (pt x 0)) ((t - t₀) • Kt' (t₀ + u * (t - t₀))) u := (k1.scomp u a0).add_const _
        have a2 := (hVd _ (hl u hu) _ hq).hasFDerivAt.comp_hasDerivAt u a1
        rw [map_smul, smul_eq_mul] at a2
        rw [hV]; exact a2
      · have a1 := dirB _ (hl u hu) _ hq hh _ Bt k2 hBt (fun p hp h4 c => (hdual _ (hl u hu) p hp h4 c).1) N2
        rw [abs_mul]
        calc _ ≤ 1 * (W / 20) := mul_le_mul htt a1 (abs_nonneg _) zero_le_one
          _ = _ := one_mul _) (by (try dsimp only); rw [zero_mul, add_zero]; have := step2 x hx; linarith) 1 ⟨zero_le_one, le_rfl⟩
    try dsimp only at h1
    rw [zero_mul, add_zero, one_mul, add_sub_cancel] at h1
    have := step2 x hx
    linarith
  refine ⟨v, xb, b1, ?_, fun x hx t ht => ?_⟩
  · have hq : 0 ≤ 1 - 2 * r / Rx := by rw [sub_nonneg, div_le_one hRx]; linarith
    rw [hxb, norm_smul, Real.norm_of_nonneg hq]
    calc _ ≤ (1 - 2 * r / Rx) * Rx + r := by gcongr
      _ = Rx - r := by field_simp; ring
      _ ≤ _ := by linarith
  · have h1 := step3 x hx t ht
    have h2 := hVsW t ht
    have h3 := hptS x 0 ((hball x hx).1.trans (by linarith)) (by rw [norm_zero]; exact hRY.le)
    rw [hpt] at h1 h3
    exact ⟨h3, by linarith⟩

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.lem_cyl
