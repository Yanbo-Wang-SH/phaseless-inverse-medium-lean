import PaperVerify.IM8PlBranch
import PaperVerify.IM8PlNum

/-!
# lem:poles (Local recovery from the diagonal)

`μ = E_j^{-1} = e^{-p}`, `p = p_j`, `q = p_{j-1}`, `p₁ = p_{j+1}`, `p₂ = p_{j+2}`, `ν = 1/(100(s+3))`.
The factor `M_*` times a polynomial in the paper is written `B = C₀nᵃe^q` (`1 ≤ M_* ≤ E_{j-1}`).
The scale conditions are written `K(1+q+log n) ≤ p`, `Kp ≤ p₁`, `Kp₁ ≤ p₂`; they follow from the table of
scales.

`PolesHyp` collects the hypotheses: the net `N` (polynomially many points, separation `≥ c₁n^{-10}`,
`3n^{-20}`-neighborhoods inside the shell `A`), the expansion, bounds and Lipschitz bounds for `𝒟₀, 𝒫, H` in the
`c₀n^{-10}`-neighborhood of each center, holomorphic extension along every real line, the extension `Pt` of
`𝒫(w+te,w)` to `|t| < d₀`, and the dual norm bound.
**`lem_poles`**: `|𝒫(w+te,w)| ≤ e^{-c p_j}` for `|t| ≤ 10n^{-3}`.
-/

open MeasureTheory Metric Set Filter

namespace PaperVerify.IM8

noncomputable def nuP (s : ℝ) : ℝ := 1 / (100 * (s + 3))

structure PolesHyp (Φ : Prof) (s k C₀ c₀ c₁ d₀ R₀ : ℝ) (a n : ℕ) (dn h : ℝ) (q p p₂ : ℝ) (A : Set E3) (N : Finset E3)
    (Dsh D0 : E3 → ℝ) (P H : E3 → E3 → ℝ) (Pt : E3 → E3 → ℂ → ℂ) (B : ℝ) : Prop where
  hdn : dn = (n : ℝ) ^ (-10 : ℤ)
  hh : h = (n : ℝ) ^ (-20 : ℤ)
  hB : B = C₀ * (n : ℝ) ^ a * Real.exp q
  card : (N.card : ℝ) ≤ C₀ * (n : ℝ) ^ a
  ball : ∀ w ∈ N, ‖w‖ ≤ R₀
  sep : ∀ w ∈ N, ∀ w' ∈ N, w' ≠ w → c₁ * dn ≤ dist w w'
  clear : ∀ w ∈ N, closedBall w (3 * h) ⊆ A
  meas : Measurable Dsh
  bdd : ∃ Cb : ℝ, ∀ z, |Dsh z| ≤ Cb
  expn : ∀ w ∈ N, ∀ z ∈ closedBall w (c₀ * dn),
    |Dsh z - (D0 z + ∫ x, Φ.us N (Real.exp (-p)) (Real.exp (-(nuP s * p))) x * (kk k z x * P z x + H z x))| ≤
      B * (Real.exp (-((2 - 6 * nuP s) * p)) + Real.exp (-p₂))
  lipD : ∀ w ∈ N, ∀ z ∈ closedBall w (c₀ * dn), ∀ z' ∈ closedBall w (c₀ * dn),
    |D0 z - D0 z'| ≤ B * dist z z'
  bP : ∀ w ∈ N, ∀ w' ∈ N, ∀ z ∈ closedBall w (c₀ * dn), ∀ x ∈ closedBall w' (c₀ * dn), |P z x| ≤ B
  lipP : ∀ w ∈ N, ∀ w' ∈ N, ∀ z ∈ closedBall w (c₀ * dn), ∀ z' ∈ closedBall w (c₀ * dn),
    ∀ x ∈ closedBall w' (c₀ * dn), ∀ x' ∈ closedBall w' (c₀ * dn),
      |P z x - P z' x'| ≤ B * (dist z z' + dist x x')
  lipH : ∀ w ∈ N, ∀ w' ∈ N, ∀ z ∈ closedBall w (c₀ * dn), ∀ z' ∈ closedBall w (c₀ * dn),
    ∀ x ∈ closedBall w' (c₀ * dn), ∀ x' ∈ closedBall w' (c₀ * dn),
      |H z x - H z' x'| ≤ B * (dist z z' + dist x x')
  holD : ∀ w ∈ N, ∀ e : E3, ‖e‖ = 1 → ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 (c₀ * dn)) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) (c₀ * dn), ‖f z‖ ≤ B) ∧
    ∀ t : ℝ, |t| < c₀ * dn → f t = D0 (w + t • e)
  holP : ∀ w ∈ N, ∀ w' ∈ N, ∀ e : E3, ‖e‖ = 1 → ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 (c₀ * dn)) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) (c₀ * dn), ‖f z‖ ≤ B) ∧
    ∀ t : ℝ, |t| < c₀ * dn → f t = P (w + t • e) w'
  holH : ∀ w ∈ N, ∀ w' ∈ N, ∀ e : E3, ‖e‖ = 1 → ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 (c₀ * dn)) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) (c₀ * dn), ‖f z‖ ≤ B) ∧
    ∀ t : ℝ, |t| < c₀ * dn → f t = H (w + t • e) w'
  ext : ∀ w ∈ N, ∀ e : E3, ‖e‖ = 1 → DifferentiableOn ℂ (Pt w e) (Metric.ball 0 d₀) ∧
    (∀ d' < d₀, ∀ t : ℂ, ‖t‖ ≤ d' → ‖Pt w e t‖ ≤ B * Real.exp (C₀ * n * d')) ∧
    ∀ t : ℝ, |t| < d₀ → |t| < c₀ * dn → Pt w e t = P (w + t • e) w
  dual : ∀ F : shell s A, |∫ z, (iF F.1 z).re * Dsh z| ≤ Real.exp (-p₂) * ‖F‖

theorem lipcont {f : E3 → ℝ} {S : Set E3} {B : ℝ} (h : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ B * dist x y) : ContinuousOn f S :=
  (LipschitzOnWith.of_dist_le' (K := B) fun x hx y hy => by rw [Real.dist_eq]; exact h x hx y hy).continuousOn

theorem st1_geo {N : Finset E3} {c : ℝ} {ε r h : ℝ} (hsp : 3 * h ≤ c) (hεh : ε ≤ h / 4) (hrh : r ≤ h / 4) {w : E3} (hw : w ∈ N)
    (hsep : ∀ w ∈ N, ∀ w' ∈ N, w' ≠ w → c ≤ dist w w') {y : E3} (h1 : h ≤ dist y w) (h2 : dist y w ≤ 2 * h) :
    ∀ z ∈ closedBall y ε, ∀ w' ∈ N, ∀ x ∈ closedBall w' r, h / 2 ≤ dist z x := by
  intro z hz' w' hw' x hx
  rw [mem_closedBall] at hz' hx
  have h1 : h ≤ dist y w' := by
    by_cases hww : w' = w
    · rw [hww]; exact h1
    · have h2 := hsep w hw w' hw' hww
      have h3 := dist_triangle w y w'
      rw [dist_comm w y] at h3; linarith
  have h4 := dist_triangle y z w'
  have h5 := dist_triangle z x w'
  rw [dist_comm y z] at h4; linarith

theorem st1_cont {k g B r τ : ℝ} (hg : 0 < g) {z w' : E3} {P H : E3 → E3 → ℝ} (hz : ∀ x ∈ closedBall w' r, g ≤ dist z x) (hx : closedBall w' r ⊆ closedBall w' τ)
    (hP : ∀ x ∈ closedBall w' τ, ∀ x' ∈ closedBall w' τ, |P z x - P z x'| ≤ B * dist x x')
    (hH : ∀ x ∈ closedBall w' τ, ∀ x' ∈ closedBall w' τ, |H z x - H z x'| ≤ B * dist x x') :
    ContinuousOn (fun x => kk k z x * P z x + H z x) (closedBall w' r) := by
  have c1 : ContinuousOn (P z) (closedBall w' r) := lipcont (B := B) fun x h x' h' => hP x (hx h) x' (hx h')
  have c2 : ContinuousOn (H z) (closedBall w' r) := lipcont (B := B) fun x h x' h' => hH x (hx h) x' (hx h')
  have hd : Continuous fun x : E3 => dist z x := continuous_const.dist continuous_id
  have e : kk k z = fun x => Real.cos (k * dist z x) / (4 * Real.pi * dist z x) := rfl
  have c3 : ContinuousOn (kk k z) (closedBall w' r) := by
    rw [e]
    refine (Real.continuous_cos.comp (continuous_const.mul hd)).continuousOn.div (continuous_const.mul hd).continuousOn fun x hx' => ?_
    have h1 : 0 < dist z x := hg.trans_le (hz x hx')
    have h2 := Real.pi_pos
    positivity
  exact (c3.mul c1).add c2

theorem st1_L {k h B : ℝ} (hk : 0 ≤ k) (hB : 0 ≤ B) (hh0 : 0 < h) (hh1 : h ≤ 1) : B ≤ B * (k + 3) / (h / 2) ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : (h / 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  calc B * (h / 2) ^ 2 ≤ B * 1 := by gcongr
    _ ≤ B * (k + 3) := by gcongr; linarith

theorem st1_Q {Φ : Prof} {s Q : ℝ} (hs : 3 / 2 < s) (hQ : 0 ≤ Q) {A : Set E3} {Dsh : E3 → ℝ} (hd : ∀ F : shell s A, |∫ z, (iF F.1 z).re * Dsh z| ≤ Q * ‖F‖)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {y : E3} (hcl : closedBall y ε ⊆ A) :
    |∫ z, bmp Φ.φ ε y z * Dsh z| ≤ Q * (Φ.Cp s * ε ^ (-(s + 3 / 2))) := by
  obtain ⟨F, hF1, hF2⟩ := Φ.shell_bump hs hε hε1 hcl
  have h1 := hd F
  have e : (fun z => (iF F.1 z).re * Dsh z) = fun z => bmp Φ.φ ε y z * Dsh z := by
    funext z; rw [hF1, Complex.ofReal_re]
  rw [e] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hF2 hQ)

set_option maxHeartbeats 1000000 in
/-- Step 1, abstract form. -/
theorem step1_core (Φ : Prof) {s k τ c B E1 Q μ h ε r : ℝ} {A : Set E3} {N : Finset E3}
    {Dsh D0 : E3 → ℝ} {P H : E3 → E3 → ℝ} (hs : 3 / 2 < s) (hk : 0 ≤ k) (hB0 : 0 ≤ B) (hμ : 0 ≤ μ) (hQ : 0 ≤ Q)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (h3τ : 3 * h ≤ τ) (hε : 0 < ε) (hr : 0 < r) (hεh : ε ≤ h / 4) (hrh : r ≤ h / 4) (hsp : 3 * h ≤ c)
    (B1 : ∀ w ∈ N, ∀ z ∈ closedBall w τ, |Dsh z - (D0 z + ∫ x, Φ.us N μ r x * (kk k z x * P z x + H z x))| ≤ E1)
    (B2 : ∀ w ∈ N, ∀ z ∈ closedBall w τ, ∀ z' ∈ closedBall w τ, |D0 z - D0 z'| ≤ B * dist z z')
    (B3 : ∀ w ∈ N, ∀ w' ∈ N, ∀ z ∈ closedBall w τ, ∀ x ∈ closedBall w' τ, |P z x| ≤ B)
    (B4 : ∀ w ∈ N, ∀ w' ∈ N, ∀ z ∈ closedBall w τ, ∀ z' ∈ closedBall w τ, ∀ x ∈ closedBall w' τ, ∀ x' ∈ closedBall w' τ,
      |P z x - P z' x'| ≤ B * (dist z z' + dist x x'))
    (B5 : ∀ w ∈ N, ∀ w' ∈ N, ∀ z ∈ closedBall w τ, ∀ z' ∈ closedBall w τ, ∀ x ∈ closedBall w' τ, ∀ x' ∈ closedBall w' τ,
      |H z x - H z' x'| ≤ B * (dist z z' + dist x x'))
    (B6 : ∀ w ∈ N, ∀ w' ∈ N, w' ≠ w → c ≤ dist w w') (B7 : ∀ F : shell s A, |∫ z, (iF F.1 z).re * Dsh z| ≤ Q * ‖F‖)
    (B8 : ∀ w ∈ N, closedBall w (3 * h) ⊆ A) (B9 : Measurable Dsh) {Cb : ℝ} (hCb : ∀ z, |Dsh z| ≤ Cb)
    {w y : E3} (hw : w ∈ N) (ht1 : h ≤ dist y w) (ht2 : dist y w ≤ 2 * h) :
    |D0 y + μ * ∑ w' ∈ N, (kk k y w' * P y w' + H y w')| ≤
      Q * (Φ.Cp s * ε ^ (-(s + 3 / 2))) + (E1 + B * (k + 3) / (h / 2) ^ 2 * ε + μ * (N.card * (B * (k + 3) / (h / 2) ^ 2 * (ε + r)))) := by
  have hz : ∀ z ∈ closedBall y ε, z ∈ closedBall w (3 * h) := fun z hz => by
    rw [mem_closedBall] at hz ⊢
    have := dist_triangle z y w; linarith
  have hzτ : ∀ z ∈ closedBall y ε, z ∈ closedBall w τ := fun z hz' => closedBall_subset_closedBall h3τ (hz z hz')
  have hyτ : y ∈ closedBall w τ := hzτ y (mem_closedBall_self hε.le)
  have hxτ : ∀ w' : E3, closedBall w' r ⊆ closedBall w' τ := fun w' => closedBall_subset_closedBall (by linarith)
  have hg := st1_geo hsp hεh hrh hw B6 ht1 ht2
  have hyg : ∀ w' ∈ N, h / 2 ≤ dist y w' := fun w' hw' =>
    hg y (mem_closedBall_self hε.le) w' hw' w' (mem_closedBall_self hr.le)
  have hw'τ : ∀ w' : E3, w' ∈ closedBall w' τ := fun w' => mem_closedBall_self (by linarith)
  have hh2 : 0 < h / 2 := by linarith
  have hL := st1_L hk hB0 hh0 hh1
  obtain ⟨L, hLd⟩ : ∃ L, L = B * (k + 3) / (h / 2) ^ 2 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hLd]; positivity
  have hJ : ∀ z ∈ closedBall y ε, ∀ w' ∈ N, ∀ x ∈ closedBall w' r,
      |(kk k z x * P z x + H z x) - (kk k y w' * P y w' + H y w')| ≤ L * (ε + r) := by
    intro z hz' w' hw' x hx
    have h1 := J_lip hk hh2 (by linarith) (hg z hz' w' hw' x hx) (hyg w' hw')
      (B3 w hw w' hw' y hyτ w' (hw'τ w'))
      (B4 w hw w' hw' z (hzτ z hz') y hyτ x (hxτ w' hx) w' (hw'τ w'))
      (B5 w hw w' hw' z (hzτ z hz') y hyτ x (hxτ w' hx) w' (hw'τ w'))
    rw [← hLd] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hz' hx) hL0)
  have hJc : ∀ z ∈ closedBall y ε, ∀ w' ∈ N, ContinuousOn (fun x => kk k z x * P z x + H z x) (closedBall w' r) := fun z hz' w' hw' =>
    st1_cont (B := B) hh2 (hg z hz' w' hw') (hxτ w')
      (fun x hx x' hx' => by have := B4 w hw w' hw' z (hzτ z hz') z (hzτ z hz') x hx x' hx'; rwa [dist_self, zero_add] at this)
      (fun x hx x' hx' => by have := B5 w hw w' hw' z (hzτ z hz') z (hzτ z hz') x hx x' hx'; rwa [dist_self, zero_add] at this)
  have hD : ∀ z ∈ closedBall y ε, |D0 z - D0 y| ≤ L * ε := fun z hz' =>
    (B2 w hw z (hzτ z hz') y hyτ).trans (by rw [hLd]; exact mul_le_mul hL hz' dist_nonneg (hB0.trans hL))
  have hQ' := st1_Q (Φ := Φ) hs hQ B7 hε (by linarith) (fun z hz' => B8 w hw (hz z hz'))
  have hfin := Φ.point_replace (J := fun z x => kk k z x * P z x + H z x) hμ hr hε B9 hCb (fun z hz' => B1 w hw z (hzτ z hz')) hD hJc hJ hQ'
  rw [← hLd]
  exact hfin

/-- Conclusion of Step 1. -/
theorem step1 {Φ : Prof} {s k C₀ c₀ c₁ d₀ R₀ : ℝ} {a n : ℕ} {q p p₁ p₂ : ℝ} {A : Set E3} {N : Finset E3}
    {Dsh D0 : E3 → ℝ} {P H : E3 → E3 → ℝ} {Pt : E3 → E3 → ℂ → ℂ} {B : ℝ} {dn h : ℝ} (hs : 3 / 2 < s) (hk : 0 ≤ k)
    (HH : PolesHyp Φ s k C₀ c₀ c₁ d₀ R₀ a n dn h q p p₂ A N Dsh D0 P H Pt B) (hB0 : 0 ≤ B) (hp1 : 0 ≤ p₁)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (h3τ : 3 * h ≤ c₀ * dn)
    (hεh : Real.exp (-p₁) ≤ h / 4) (hrh : Real.exp (-(nuP s * p)) ≤ h / 4)
    (hsp : 3 * h ≤ c₁ * dn) {w e : E3} (hw : w ∈ N) (he : ‖e‖ = 1) {t : ℝ}
    (ht1 : h ≤ |t|) (ht2 : |t| ≤ 2 * h) :
    |D0 (w + t • e) + Real.exp (-p) * ∑ w' ∈ N, (kk k (w + t • e) w' * P (w + t • e) w' + H (w + t • e) w')| ≤
      Real.exp (-p₂) * (Φ.Cp s * Real.exp (-p₁) ^ (-(s + 3 / 2))) +
        (B * (Real.exp (-((2 - 6 * nuP s) * p)) + Real.exp (-p₂)) +
          B * (k + 3) / (h / 2) ^ 2 * Real.exp (-p₁) +
          Real.exp (-p) * (N.card * (B * (k + 3) / (h / 2) ^ 2 * (Real.exp (-p₁) + Real.exp (-(nuP s * p)))))) := by
  obtain ⟨Cb, hCb⟩ := HH.bdd
  have hyw : dist (w + t • e) w = |t| := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]
  exact step1_core Φ hs hk hB0 (Real.exp_pos _).le (Real.exp_pos _).le hh0 hh1 h3τ (Real.exp_pos _) (Real.exp_pos _) hεh hrh hsp
    HH.expn HH.lipD HH.bP HH.lipP HH.lipH HH.sep HH.dual HH.clear HH.meas hCb hw (by rw [hyw]; exact ht1) (by rw [hyw]; exact ht2)

/-- Comparison of the terms of `Y`. -/
theorem pl_Y {k C₀ q E' cp νp L Y₀ : ℝ} {n : ℝ} {a : ℕ} (hk : 0 ≤ k) (hC₀ : 1 ≤ C₀) (hE : 0 < E') (hcp : 0 ≤ cp) (hq : 0 ≤ q) (hn : 24 ≤ n)
    (hL : L = Real.log n) (hY₀ : Y₀ = C₀ ^ 2 * (4 * (k + 3) + Real.exp k + 4 * Real.pi * (E' + 3) + Real.exp C₀) + cp + 1)
    (hmain : 1000 * (Real.log Y₀ + (2 * a + 40) + 20) * (1 + q + L) ≤ νp) : ∃ Y : ℝ, 0 ≤ Y ∧ Y ≤ Real.exp (νp / 1000 - 2) ∧ cp ≤ Y ∧
      ∀ X : ℝ, 0 ≤ X → X ≤ 4 * (k + 3) + Real.exp k + 4 * Real.pi * (E' + 3) + Real.exp C₀ →
        ∀ m : ℕ, m ≤ 40 → X * (C₀ * n ^ a) * (C₀ * n ^ a * Real.exp q) * n ^ m ≤ Y := by
  have hn0 : 0 < n := by linarith
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_nonneg (by linarith)
  have hpi := Real.pi_pos
  obtain ⟨S, hS⟩ : ∃ S, S = 4 * (k + 3) + Real.exp k + 4 * Real.pi * (E' + 3) + Real.exp C₀ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  rw [← hS] at hY₀
  have hCS : 0 ≤ C₀ ^ 2 * S := by positivity
  have hY1 : 1 ≤ Y₀ := by rw [hY₀]; linarith
  have hY00 : 0 < Y₀ := by linarith
  have hl : 0 ≤ Real.log Y₀ := Real.log_nonneg hY1
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hnpow : ∀ m : ℕ, n ^ m = Real.exp (m * L) := fun m => by rw [Real.exp_nat_mul, hL, Real.exp_log hn0]
  refine ⟨Y₀ * n ^ (2 * a + 40) * Real.exp q, by positivity, ?_, ?_, ?_⟩
  · have e1 : Y₀ * n ^ (2 * a + 40) * Real.exp q = Real.exp (Real.log Y₀ + ((2 * a + 40 : ℕ) : ℝ) * L + q) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hY00, hnpow]
    rw [e1]
    apply Real.exp_le_exp.mpr
    push_cast
    have a1 : 0 ≤ Real.log Y₀ * q := by positivity
    have a2 : 0 ≤ Real.log Y₀ * L := by positivity
    have a3 : 0 ≤ (a : ℝ) * q := by positivity
    have a4 : 0 ≤ (a : ℝ) * L := by positivity
    linarith
  · have e4 : (1 : ℝ) ≤ n ^ (2 * a + 40) := one_le_pow₀ (by linarith)
    have e5 : 1 ≤ Real.exp q := Real.one_le_exp hq
    calc cp ≤ Y₀ * 1 * 1 := by rw [hY₀]; linarith
      _ ≤ _ := by gcongr
  · intro X hX0 hX m hm
    rw [← hS] at hX
    calc X * (C₀ * n ^ a) * (C₀ * n ^ a * Real.exp q) * n ^ m = (C₀ ^ 2 * X) * n ^ (2 * a + m) * Real.exp q := by ring
      _ ≤ _ := by
          have h5 : C₀ ^ 2 * X ≤ Y₀ := by rw [hY₀]; have := mul_le_mul_of_nonneg_left hX (sq_nonneg C₀); linarith
          have h6 : n ^ (2 * a + m) ≤ n ^ (2 * a + 40) := pow_le_pow_right₀ (by linarith) (by omega)
          gcongr

/-- Elementary properties of `h = n^{-20}` and `d = n^{-10}`. -/
theorem pl_small {n d h c₂ : ℝ} (hn : 24 ≤ n) (hc2 : 0 < c₂) (hc21 : c₂ ≤ 1) (hnc : 6 ≤ c₂ * n) (hd : d = n ^ (-10 : ℤ)) (hh : h = n ^ (-20 : ℤ)) :
    0 < d ∧ 0 < h ∧ d ≤ 1 / 24 ∧ d * n ≤ 1 ∧ 6 * h ≤ c₂ * d ∧ 2 * h ≤ d ∧ h ≤ 1 ∧ h * n ≤ 1 ∧ n ^ 40 = (h ^ 2)⁻¹ ∧ d ≤ n ^ (-3 : ℤ) ∧ d ≤ n ^ (-1 : ℤ) := by
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by rw [hd]; positivity
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhd : h = d * d := by rw [hh, hd, ← zpow_add₀ hn0.ne']; norm_num
  have hdn : d * n ≤ 1 := by
    rw [hd, ← zpow_add_one₀ hn0.ne']; exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have hd1 : d ≤ 1 / 24 := by nlinarith
  have h6 : 6 * d ≤ c₂ := by
    have h1 := mul_le_mul_of_nonneg_right hnc hd0.le
    have h2 : c₂ * n * d = c₂ * (d * n) := by ring
    have h3 := mul_le_mul_of_nonneg_left hdn hc2.le
    linarith
  refine ⟨hd0, hh0, hd1, hdn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hhd]; have := mul_le_mul_of_nonneg_right h6 hd0.le; linarith
  · rw [hhd]; have := mul_le_mul_of_nonneg_right hd1 hd0.le; linarith
  · rw [hhd]; have := mul_le_mul_of_nonneg_right hd1 hd0.le; linarith
  · rw [hhd]; have := mul_le_mul_of_nonneg_left hdn hd0.le; linarith
  · rw [hh, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_neg]; norm_num
  · rw [hd]; exact zpow_le_zpow_right₀ (by linarith) (by norm_num)
  · rw [hd]; exact zpow_le_zpow_right₀ (by linarith) (by norm_num)

theorem pl_exp4 {n h L X : ℝ} (hn : 0 < n) (hL : L = Real.log n) (hh : h = n ^ (-20 : ℤ)) (hX : 20 * L + 2 ≤ X) : Real.exp (-X) ≤ h / 4 := by
  have e1 : h = Real.exp (-(20 * L)) := by
    have : Real.exp (20 * L) = n ^ 20 := by
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, hL, Real.exp_log hn]
    rw [hh, Real.exp_neg, this, zpow_neg]; norm_cast
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; have := Real.exp_one_gt_d9; nlinarith
  rw [le_div_iff₀ (by norm_num), e1]
  calc Real.exp (-X) * 4 ≤ Real.exp (-(20 * L + 2)) * Real.exp 2 := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem pl_M1 {k μ B D1 R0 X : ℝ} {cN : ℕ} (hk : 0 ≤ k) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hB : 0 ≤ B) (hD0 : 0 < D1) (hD1 : D1 ≤ 1) (hX : 1 ≤ X)
    (hc : (cN : ℝ) ≤ X) : 0 ≤ M1b k μ B D1 R0 cN ∧
      M1b k μ B D1 R0 cN ≤ (Real.exp k + 4 * Real.pi * (Real.exp (2 * k * (2 * R0)) + 3)) * X * B := by
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2 * k * (2 * R0)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hpi := Real.pi_pos
  unfold M1b
  rw [← hE]
  refine ⟨by positivity, ?_⟩
  have e1 : Real.exp (k * D1) ≤ Real.exp k := Real.exp_le_exp.mpr (by nlinarith)
  have hXB : B ≤ X * B := le_mul_of_one_le_left hB hX
  have e2 : μ * (Real.exp (k * D1) * B) ≤ Real.exp k * (X * B) := by
    calc _ ≤ 1 * (Real.exp k * (X * B)) := by gcongr
      _ = _ := one_mul _
  have f1 : B + μ * (B + cN * (E / (5 * D1) * B + B)) ≤ B + 1 * (B + X * (E / (5 * D1) * B + B)) := by gcongr
  have f2 : D1 * (B + 1 * (B + X * (E / (5 * D1) * B + B))) = D1 * (2 * B + X * B) + X * (E / 5) * B := by field_simp; ring
  have f3 : D1 * (2 * B + X * B) ≤ 1 * (2 * (X * B) + X * B) := by gcongr
  have f4 : X * (E / 5) * B ≤ X * E * B := by gcongr; linarith
  have f5 := mul_le_mul_of_nonneg_left f1 hD0.le
  have f6 : D1 * (B + μ * (B + cN * (E / (5 * D1) * B + B))) ≤ (E + 3) * (X * B) := by linarith
  have f7 := mul_le_mul_of_nonneg_left f6 (by positivity : 0 ≤ 4 * Real.pi)
  calc _ = μ * (Real.exp (k * D1) * B) + 4 * Real.pi * (D1 * (B + μ * (B + cN * (E / (5 * D1) * B + B)))) := by ring
    _ ≤ Real.exp k * (X * B) + 4 * Real.pi * ((E + 3) * (X * B)) := add_le_add e2 f7
    _ = _ := by ring

/-- Numerical bound for Step 1. -/
theorem step1_num {s ν p p₁ p₂ Y k B h X cp cN : ℝ} (hs : 3 / 2 < s) (hν : 0 < ν) (hν1 : ν ≤ 1 / 100) (hp0 : 0 ≤ p) (h1 : 3 * p ≤ p₁)
    (h2 : (s + 3) * p₁ ≤ p₂) (hY0 : 0 ≤ Y) (hY6 : 6 * Y ≤ Real.exp (ν / 2 * p)) (hk : 0 ≤ k) (hB : 0 ≤ B) (hh0 : 0 < h) (hh1 : h ≤ 1) (hX : 1 ≤ X)
    (hcp : cp ≤ Y) (hcN0 : 0 ≤ cN) (hcN : cN ≤ X) (hY : 4 * (k + 3) * X * B * (h ^ 2)⁻¹ ≤ Y) :
    Real.exp (-p₂) * (cp * Real.exp (-p₁) ^ (-(s + 3 / 2))) +
        (B * (Real.exp (-((2 - 6 * ν) * p)) + Real.exp (-p₂)) +
          B * (k + 3) / (h / 2) ^ 2 * Real.exp (-p₁) +
          Real.exp (-p) * (cN * (B * (k + 3) / (h / 2) ^ 2 * (Real.exp (-p₁) + Real.exp (-(ν * p)))))) ≤ Real.exp (-((1 + ν / 2) * p)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = 4 * (k + 3) * B * (h ^ 2)⁻¹ := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have e1 : B * (k + 3) / (h / 2) ^ 2 = W := by rw [hW]; field_simp; norm_num
  have hXW : X * W ≤ Y := by rw [hW]; refine le_trans (le_of_eq ?_) hY; ring
  have hWY : W ≤ Y := (le_mul_of_one_le_left hW0 hX).trans hXW
  have hBW : B ≤ W := by
    rw [hW]
    have : (1 : ℝ) ≤ (h ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hh0.le hh1)
    calc B = 1 * B * 1 := by ring
      _ ≤ 4 * (k + 3) * B * (h ^ 2)⁻¹ := by gcongr; linarith
  rw [e1]
  refine sig_num (s := s) (ν := ν) (p := p) (p1 := p₁) (p2 := p₂) (Y := Y) (by linarith) hν hν1 hp0 h1 h2 hY0 hY6 ?_ ?_ ?_ ?_
  · have e2 : Real.exp (-p₂) * (cp * Real.exp (-p₁) ^ (-(s + 3 / 2))) = cp * Real.exp ((s + 3 / 2) * p₁ - p₂) := by
      rw [← Real.exp_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [e2]; gcongr
  · have := hBW.trans hWY; gcongr
  · gcongr
  · obtain ⟨T, hT⟩ : ∃ T, T = Real.exp (-p₁) + Real.exp (-(ν * p)) := ⟨_, rfl⟩
    have hT0 : 0 ≤ T := by rw [hT]; positivity
    rw [← hT]
    calc Real.exp (-p) * (cN * (W * T)) ≤ Real.exp (-p) * (X * (W * T)) := by gcongr
      _ = X * W * (Real.exp (-p) * T) := by ring
      _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
/-- **lem:poles**. -/
theorem lem_poles (Φ : Prof) {s k C₀ c₀ c₁ d₀ R₀ : ℝ} (hs : 3 / 2 < s) (hk : 0 ≤ k) (hC₀ : 1 ≤ C₀) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hd₀ : 0 < d₀) (a : ℕ) : ∃ (K c : ℝ) (n₀ : ℕ), 0 < K ∧ 0 < c ∧ ∀ n ≥ n₀, ∀ q p p₁ p₂ : ℝ, 0 ≤ q →
      K * (1 + q + Real.log n) ≤ p → K * p ≤ p₁ → K * p₁ ≤ p₂ →
      ∀ (A : Set E3) (N : Finset E3) (Dsh D0 : E3 → ℝ) (P H : E3 → E3 → ℝ) (Pt : E3 → E3 → ℂ → ℂ) (dn h B : ℝ),
      PolesHyp Φ s k C₀ c₀ c₁ d₀ R₀ a n dn h q p p₂ A N Dsh D0 P H Pt B →
      ∀ w ∈ N, ∀ e : E3, ‖e‖ = 1 → ∀ x : ℝ, |x| ≤ 10 * (n : ℝ) ^ (-3 : ℤ) → ‖Pt w e x‖ ≤ Real.exp (-(c * p)) := by
  have hν : 0 < nuP s := by unfold nuP; have : 0 < s + 3 := by linarith
                            positivity
  have hν1 : nuP s ≤ 1 / 100 := by
    unfold nuP; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  obtain ⟨ν, hνdef⟩ : ∃ ν, ν = nuP s := ⟨_, rfl⟩
  rw [← hνdef] at hν hν1
  obtain ⟨c₂, hc2⟩ : ∃ c₂, c₂ = min (min (c₀ / 2) (c₁ / 5)) 1 := ⟨_, rfl⟩
  have hc20 : 0 < c₂ := by rw [hc2]; positivity
  have hc21 : c₂ ≤ 1 := by rw [hc2]; exact min_le_right _ _
  have hc2a : c₂ ≤ c₀ / 2 := by rw [hc2]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hc2b : c₂ ≤ c₁ / 5 := by rw [hc2]; exact (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨E', hE'⟩ : ∃ E', E' = Real.exp (2 * k * (2 * R₀)) := ⟨_, rfl⟩
  have hE0 : 0 < E' := by rw [hE']; exact Real.exp_pos _
  have hCp : 0 ≤ Φ.Cp s := Real.sqrt_nonneg _
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀, Y₀ = C₀ ^ 2 * (4 * (k + 3) + Real.exp k + 4 * Real.pi * (E' + 3) + Real.exp C₀) + Φ.Cp s + 1 := ⟨_, rfl⟩
  have hY₀1 : 1 ≤ Y₀ := by
    rw [hY₀]
    have : 0 ≤ C₀ ^ 2 * (4 * (k + 3) + Real.exp k + 4 * Real.pi * (E' + 3) + Real.exp C₀) := by have := Real.pi_pos; positivity
    linarith
  have hlY : 0 ≤ Real.log Y₀ := Real.log_nonneg hY₀1
  have haa : (0 : ℝ) ≤ a := a.cast_nonneg
  obtain ⟨U, hU⟩ : ∃ U, U = Real.log Y₀ + (2 * a + 40) + 20 := ⟨_, rfl⟩
  have hU60 : 60 ≤ U := by rw [hU]; linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1000 / ν * U + s + 5 := ⟨_, rfl⟩
  have hKν : 1000 * U ≤ ν * K := by
    have e1 : ν * (1000 / ν * U) = 1000 * U := by field_simp
    have e2 : ν * K = ν * (1000 / ν * U) + ν * (s + 5) := by rw [hK]; ring
    have e3 : 0 ≤ ν * (s + 5) := by have : 0 < s + 5 := by linarith
                                    positivity
    linarith
  have hKs : s + 5 ≤ K := by rw [hK]; have : 0 ≤ 1000 / ν * U := by positivity
                             linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max (max (max 24 (2 * k)) (6 / c₂)) (max (Real.exp (400 / ν)) (2 / d₀)))
  refine ⟨K, ν / 200, n₁, hK0, by positivity, ?_⟩
  intro n hn q p p₁ p₂ hq h1 h2 h3 A N Dsh D0 P H Pt dn h B HH w hw e he x hx
  have hnn : max (max (max 24 (2 * k)) (6 / c₂)) (max (Real.exp (400 / ν)) (2 / d₀)) ≤ (n : ℝ) := hn₁.trans (by exact_mod_cast hn)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n : ℝ) := ⟨_, rfl⟩
  rw [← hm] at hnn
  have hn24 : 24 ≤ m := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hnn
  have hn2k : 2 * k ≤ m := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hnn
  have hnc : 6 ≤ c₂ * m := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans hnn
    rw [div_le_iff₀ hc20] at this; linarith
  have hnd : 2 ≤ d₀ * m := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hnn
    rw [div_le_iff₀ hd₀] at this; linarith
  have hn0 : 0 < m := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log m := ⟨_, rfl⟩
  rw [← hm, ← hL] at h1
  have hL4 : 400 / ν ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hn0]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hnn
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL4
  have hS : 1 ≤ 1 + q + L := by linarith
  have hp0 : 0 ≤ p := (by positivity : 0 ≤ K * (1 + q + L)).trans h1
  have hmain : 1000 * U * (1 + q + L) ≤ ν * p := by
    calc _ ≤ ν * K * (1 + q + L) := by gcongr
      _ = ν * (K * (1 + q + L)) := by ring
      _ ≤ _ := by gcongr
  have hνp0 : 60000 * (1 + q + L) ≤ ν * p := by
    refine le_trans ?_ hmain
    gcongr; linarith
  have hpL : 18 * L + 10 ≤ ν * p / 100 := by linarith
  have hνp : ν * p ≤ p := by have := mul_le_mul_of_nonneg_right hν1 hp0; linarith
  have hp1 : 5 * p ≤ p₁ := by
    refine le_trans ?_ h2; gcongr; linarith
  have hp10 : 0 ≤ p₁ := by linarith
  have hp2 : (s + 3) * p₁ ≤ p₂ := by
    refine le_trans ?_ h3; gcongr; linarith
  obtain ⟨Y, hY0, hYexp, hYcp, hYcmp⟩ := pl_Y (k := k) (C₀ := C₀) (q := q) (E' := E') (cp := Φ.Cp s) (νp := ν * p) (L := L) (Y₀ := Y₀) (n := m) (a := a)
    hk hC₀ hE0 hCp hq hn24 hL hY₀ (by rw [← hU]; exact hmain)
  have hY1 : Y ≤ Real.exp (ν * p / 1000) := hYexp.trans (Real.exp_le_exp.mpr (by linarith))
  have hY6 : 6 * Y ≤ Real.exp (ν / 2 * p) := by
    have h6 : (6 : ℝ) ≤ Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; have := Real.exp_one_gt_d9; nlinarith
    calc 6 * Y ≤ Real.exp 2 * Real.exp (ν * p / 1000 - 2) := by gcongr
      _ = Real.exp (ν * p / 1000) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hdn := HH.hdn
  have hhh := HH.hh
  have hB := HH.hB
  have hcard := HH.card
  rw [← hm] at hdn hhh hB hcard hx
  obtain ⟨hd0, hh0, hd1, hdm, h6h, h2d, hh1, hhm, hm40, hd3, hdinv⟩ := pl_small hn24 hc20 hc21 hnc hdn hhh
  have hrh : Real.exp (-(ν * p)) ≤ h / 4 := pl_exp4 hn0 hL hhh (by linarith)
  have hεh : Real.exp (-p₁) ≤ h / 4 := pl_exp4 hn0 hL hhh (by linarith)
  have hna1 : (1 : ℝ) ≤ m ^ a := one_le_pow₀ (by linarith)
  obtain ⟨X, hX⟩ : ∃ X, X = C₀ * m ^ a := ⟨_, rfl⟩
  rw [← hX] at hB hcard hYcmp
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_mul_of_one_le_of_one_le hC₀ hna1
  have hB1 : 0 ≤ B := by rw [hB]; positivity
  rw [← hB] at hYcmp
  have hpi := Real.pi_pos
  have hek := Real.exp_pos k
  have heC := Real.exp_pos C₀
  have hpiE : 0 ≤ 4 * Real.pi * (E' + 3) := by positivity
  -- Step 1
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = Real.exp (-((1 + ν / 2) * p)) := ⟨_, rfl⟩
  have hc2d : c₂ * d₀ = c₂ * d₀ := rfl
  have h3τ : 3 * h ≤ c₀ * dn := by
    have := mul_le_mul_of_nonneg_right hc2a hd0.le; linarith
  have h3s : 3 * h ≤ c₁ * dn := by
    have := mul_le_mul_of_nonneg_right hc2b hd0.le
    have : 0 ≤ c₁ * dn := by positivity
    linarith
  have hσ : ∀ t : ℝ, h ≤ |t| → |t| ≤ 2 * h →
      |D0 (w + t • e) + Real.exp (-p) * ∑ w' ∈ N, (kk k (w + t • e) w' * P (w + t • e) w' + H (w + t • e) w')| ≤ σ := by
    intro t ht1 ht2
    have a1 := step1 hs hk HH hB1 hp10 hh0 hh1 h3τ hεh (by rw [← hνdef]; exact hrh) h3s hw he ht1 ht2
    rw [← hνdef] at a1
    refine a1.trans ?_
    rw [hσdef]
    have hy := hYcmp (4 * (k + 3)) (by positivity) (by linarith) 40 le_rfl
    rw [hm40] at hy
    exact step1_num hs hν hν1 hp0 (by linarith) hp2 hY0 hY6 hk hB1 hh0 hh1 hX1 hYcp (Nat.cast_nonneg _) hcard hy
  -- Step 2
  obtain ⟨Dc, dD, bD, rD⟩ := HH.holD w hw e he
  choose! Pc dP bP rP using fun w' hw' => HH.holP w hw w' hw' e he
  choose! Hc dH bH rH using fun w' hw' => HH.holH w hw w' hw' e he
  obtain ⟨dT, bT, rT⟩ := HH.ext w hw e he
  rw [← hm] at bT
  have hballR := HH.ball
  have hsepN := HH.sep
  clear HH
  have hninv : m ^ (-1 : ℤ) = m⁻¹ := zpow_neg_one _
  have hD2d : m ^ (-1 : ℤ) < d₀ := by
    rw [hninv, inv_lt_iff_one_lt_mul₀ hn0]; linarith
  have hD20 : 0 < m ^ (-1 : ℤ) := by positivity
  have hD2' : closedBall (0 : ℂ) (m ^ (-1 : ℤ)) ⊆ Metric.ball 0 d₀ := closedBall_subset_ball hD2d
  have hrsD : 10 * m ^ (-3 : ℤ) < m ^ (-1 : ℤ) := by
    have e1 : m ^ (-1 : ℤ) = m ^ (-3 : ℤ) * m ^ 2 := by rw [← zpow_natCast, ← zpow_add₀ hn0.ne']; norm_num
    rw [e1]
    have e2 : 0 < m ^ (-3 : ℤ) := by positivity
    have e3 : 10 < m ^ 2 := by nlinarith
    rw [mul_comm]; exact mul_lt_mul_of_pos_left e3 e2
  have hkh : k * (2 * h) ≤ 1 := by
    calc k * (2 * h) = 2 * k * h := by ring
      _ ≤ m * h := by gcongr
      _ ≤ 1 := by linarith
  have hp00 : 0 < p := by
    have : 0 < K * (1 + q + L) := by positivity
    linarith
  have hcd1 : c₂ * dn ≤ 1 := by
    calc c₂ * dn ≤ 1 * 1 := by gcongr; linarith
      _ = 1 := one_mul 1
  have hcd2 : c₂ * dn ≤ c₀ * dn / 2 := by have := mul_le_mul_of_nonneg_right hc2a hd0.le; linarith
  have hc0d : 0 < c₀ * dn := by positivity
  have hμ1 : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨M2, hM2⟩ : ∃ M2, M2 = B * Real.exp (C₀ * m * m ^ (-1 : ℤ)) := ⟨_, rfl⟩
  have hM2e : M2 = B * Real.exp C₀ := by
    rw [hM2, hninv]; congr 2; field_simp
  refine le_trans (branch (k := k) (μ := Real.exp (-p)) (σ := σ) (B := B) (τ := c₀ * dn) (D1 := c₂ * dn) (D2 := m ^ (-1 : ℤ))
    (M2 := M2) (h := h) (rs := 10 * m ^ (-3 : ℤ)) (R0 := R₀)
    (m1 := ⌈p / L⌉₊) (m2 := ⌈ν / 72 * p / L⌉₊) hw he hk (Real.exp_pos _) hB1 hh0 (by linarith)
    (by linarith) ?_ ?_ hkh ?_ hballR dD bD rD dP bP rP dH bH rH ?_ ?_ ?_ (by linarith) hrsD hσ x hx) ?_
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  · intro w' hw' hne
    refine le_trans ?_ (hsepN w hw w' hw' hne)
    have := mul_le_mul_of_nonneg_right hc2b hd0.le; linarith
  · refine ⟨dT.mono (ball_subset_ball hD2d.le), ?_⟩
    rw [closure_ball _ hD20.ne']
    exact dT.continuousOn.mono hD2'
  · intro z hz
    rw [hM2]
    exact bT _ hD2d z (mem_sphere_zero_iff_norm.mp hz).le
  · intro t ht
    have h1 : |t| < c₀ * dn := by linarith
    have h2 : |t| < d₀ := by linarith
    rw [rT t h2 h1, rP w hw t h1]
  · obtain ⟨g1, g2⟩ := pl_M1 (k := k) (μ := Real.exp (-p)) (B := B) (D1 := c₂ * dn) (R0 := R₀) (X := X) (cN := N.card) hk (Real.exp_pos _) hμ1 hB1
      (by positivity) hcd1 hX1 hcard
    rw [← hE'] at g2
    have e0 := hYcmp (Real.exp k + 4 * Real.pi * (E' + 3)) (by positivity) (by linarith) 0 (by norm_num)
    rw [pow_zero, mul_one] at e0
    have e1 := hYcmp (Real.exp C₀) heC.le (by linarith) 0 (by norm_num)
    rw [pow_zero, mul_one] at e1
    have g3 : M2 ≤ Y := by
      refine le_trans ?_ e1
      rw [hM2e]
      have : B ≤ X * B := le_mul_of_one_le_left hB1 hX1
      calc B * Real.exp C₀ ≤ X * B * Real.exp C₀ := by gcongr
        _ = _ := by ring
    have hfin := fin_num (ν := ν) (p := p) (L := L) (n := m) (c₂ := c₂) (σ := σ) (Y := Y) hν hν1 hL hp0 hn24 hc20 hc21 hnc hL4
      hpL hY0 hY1 (by rw [hσdef]; positivity) hσdef.le rfl rfl (g2.trans e0) g1 g3 (by rw [hM2]; positivity)
    rw [← hhh, ← hdn] at hfin
    exact hfin

end PaperVerify.IM8

#print axioms PaperVerify.IM8.step1
#print axioms PaperVerify.IM8.lem_poles
