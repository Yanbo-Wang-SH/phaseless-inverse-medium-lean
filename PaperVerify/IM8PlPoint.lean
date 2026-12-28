import PaperVerify.IM8PlBump

/-!
# lem:poles, Step 1: replacing averages and the common bump by point values

`bmp_avg`: the difference between `∫ bmp φ r w · f` and an approximate value of `f` on the ball;
**`point_replace`**: `𝒟_sh = 𝒟₀ + ∫u(x)J(·,x)dx + err`, `u = Σ_w μ bmp φ r w`, and the dual bound
`|∫ bmp φ ε y 𝒟_sh| ≤ Q` ⇒ `|𝒟₀(y) + μΣ_w J(y,w)| ≤ Q + E + Lε + μ N L(ε+r)`.
-/

open MeasureTheory Metric Set Filter

namespace PaperVerify.IM8

namespace Prof
variable (Φ : Prof)

theorem bmp_cont (r : ℝ) (w : E3) : Continuous (bmp Φ.φ r w) := by
  unfold bmp; exact continuous_const.mul (Φ.smooth.continuous.comp (by fun_prop))

theorem bmp_nonneg {r : ℝ} (hr : 0 < r) (w x : E3) : 0 ≤ bmp Φ.φ r w x := mul_nonneg (by positivity) (Φ.nonneg _)

theorem bmp_zero {r : ℝ} (hr : 0 < r) {w x : E3} (hx : x ∉ closedBall w r) : bmp Φ.φ r w x = 0 := by
  rw [bmp, Φ.supp, mul_zero]
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, lt_inv_mul_iff₀ hr, mul_one]
  rw [mem_closedBall, dist_eq_norm, not_le] at hx; exact hx

theorem bmp_one {r : ℝ} (hr : 0 < r) (w : E3) : ∫ x, bmp Φ.φ r w x = 1 := by
  unfold bmp
  rw [integral_const_mul]
  have h1 : ∫ x : E3, Φ.φ (r⁻¹ • (x - w)) = ∫ x : E3, Φ.φ (r⁻¹ • x) :=
    integral_sub_right_eq_self (fun x : E3 => Φ.φ (r⁻¹ • x)) w
  have h2 := Measure.integral_comp_smul volume Φ.φ (r⁻¹ : ℝ)
  rw [h1, h2, Φ.one]
  have h3 : |((r⁻¹) ^ Module.finrank ℝ E3)⁻¹| = r ^ 3 := by rw [abs_of_pos (by positivity)]; simp
  rw [h3, smul_eq_mul, mul_one, inv_mul_cancel₀ (by positivity)]

theorem bmp_mul_int {r : ℝ} (hr : 0 < r) {w : E3} {f : E3 → ℝ} (hf : IntegrableOn (fun x => bmp Φ.φ r w x * f x) (closedBall w r)) :
    Integrable fun x => bmp Φ.φ r w x * f x := by
  have e : (fun x => bmp Φ.φ r w x * f x) = (closedBall w r).indicator fun x => bmp Φ.φ r w x * f x := by
    funext x
    by_cases hx : x ∈ closedBall w r
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, Φ.bmp_zero hr hx, zero_mul]
  rw [e, integrable_indicator_iff measurableSet_closedBall]; exact hf

theorem bmp_int (r : ℝ) (hr : 0 < r) (w : E3) : Integrable (bmp Φ.φ r w) := by
  have h := Φ.bmp_mul_int hr (w := w) (f := fun _ => 1)
    (((Φ.bmp_cont r w).mul continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  simpa using h

theorem bmp_avg {r : ℝ} (hr : 0 < r) {w : E3} {f : E3 → ℝ} {v T : ℝ}
    (hf : Integrable fun x => bmp Φ.φ r w x * f x) (h : ∀ x ∈ closedBall w r, |f x - v| ≤ T) :
    |(∫ x, bmp Φ.φ r w x * f x) - v| ≤ T := by
  have hi := Φ.bmp_int r hr w
  have e : (∫ x, bmp Φ.φ r w x * f x) - v = ∫ x, bmp Φ.φ r w x * (f x - v) := by
    simp_rw [mul_sub]
    rw [integral_sub hf (hi.mul_const v), integral_mul_const, Φ.bmp_one hr, one_mul]
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.mul_const T) (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Φ.bmp_nonneg hr w x)]
    by_cases hx : x ∈ closedBall w r
    · exact mul_le_mul_of_nonneg_left (h x hx) (Φ.bmp_nonneg hr w x)
    · rw [Φ.bmp_zero hr hx, zero_mul, zero_mul]
  · rw [integral_mul_const, Φ.bmp_one hr, one_mul]

/-- The common bump `u = Σ_w μ bmp φ r w`. -/
noncomputable def us (N : Finset E3) (μ r : ℝ) (x : E3) : ℝ := ∑ w ∈ N, μ * bmp Φ.φ r w x

theorem us_int {N : Finset E3} {μ r : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) {f : E3 → ℝ} {v : E3 → ℝ} {T : ℝ}
    (hf : ∀ w ∈ N, ContinuousOn f (closedBall w r)) (h : ∀ w ∈ N, ∀ x ∈ closedBall w r, |f x - v w| ≤ T) :
    |(∫ x, Φ.us N μ r x * f x) - μ * ∑ w ∈ N, v w| ≤ μ * (N.card * T) := by
  have hi : ∀ w ∈ N, Integrable fun x => bmp Φ.φ r w x * f x := fun w hw =>
    Φ.bmp_mul_int hr (((Φ.bmp_cont r w).continuousOn.mul (hf w hw)).integrableOn_compact (isCompact_closedBall _ _))
  have e : ∫ x, Φ.us N μ r x * f x = μ * ∑ w ∈ N, ∫ x, bmp Φ.φ r w x * f x := by
    rw [← integral_finsetSum _ hi, ← integral_const_mul]
    congr 1; funext x
    rw [us, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [e, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hμ]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ T fun w hw => Φ.bmp_avg hr (hi w hw) (h w hw)).trans ?_
  rw [nsmul_eq_mul]

theorem point_replace {N : Finset E3} {μ r ε L E Q Cb : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) (hε : 0 < ε) {y : E3}
    {Dsh D0 : E3 → ℝ} {J : E3 → E3 → ℝ} (hDm : Measurable Dsh) (hDb : ∀ z, |Dsh z| ≤ Cb)
    (hexp : ∀ z ∈ closedBall y ε, |Dsh z - (D0 z + ∫ x, Φ.us N μ r x * J z x)| ≤ E)
    (hD0 : ∀ z ∈ closedBall y ε, |D0 z - D0 y| ≤ L * ε)
    (hJc : ∀ z ∈ closedBall y ε, ∀ w ∈ N, ContinuousOn (J z) (closedBall w r))
    (hJ : ∀ z ∈ closedBall y ε, ∀ w ∈ N, ∀ x ∈ closedBall w r, |J z x - J y w| ≤ L * (ε + r))
    (hQ : |∫ z, bmp Φ.φ ε y z * Dsh z| ≤ Q) :
    |D0 y + μ * ∑ w ∈ N, J y w| ≤ Q + (E + L * ε + μ * (N.card * (L * (ε + r)))) := by
  have h1 : ∀ z ∈ closedBall y ε, |Dsh z - (D0 y + μ * ∑ w ∈ N, J y w)| ≤ E + L * ε + μ * (N.card * (L * (ε + r))) := by
    intro z hz
    have a1 := hexp z hz
    have a2 := hD0 z hz
    have a3 := Φ.us_int hμ hr (hJc z hz) (v := fun w => J y w) (hJ z hz)
    rw [abs_le] at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hi : Integrable fun z => bmp Φ.φ ε y z * Dsh z := by
    refine (Φ.bmp_int ε hε y).mul_bdd (c := Cb) hDm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]; exact hDb z
  have h2 := Φ.bmp_avg hε hi h1
  rw [abs_le] at *
  constructor <;> linarith [h2.1, h2.2, hQ.1, hQ.2]

end Prof

/-! ## Lipschitz bound for the kernel `cos(k|z-w|)/(4π|z-w|)` -/

noncomputable def kk (k : ℝ) (z w : E3) : ℝ := Real.cos (k * dist z w) / (4 * Real.pi * dist z w)

theorem kk_lip {k g : ℝ} (hk : 0 ≤ k) (hg : 0 < g) {z w z' w' : E3} (h1 : g ≤ dist z w) (h2 : g ≤ dist z' w') :
    |kk k z w - kk k z' w'| ≤ (k / g + 1 / g ^ 2) * (dist z z' + dist w w') ∧ |kk k z w| ≤ 1 / g := by
  set a := dist z w; set b := dist z' w'
  have ha : 0 < a := hg.trans_le h1
  have hb : 0 < b := hg.trans_le h2
  have hab : |a - b| ≤ dist z z' + dist w w' := by
    have := dist_dist_dist_le z w z' w'
    rwa [Real.dist_eq] at this
  have hpi : (1 : ℝ) ≤ 4 * Real.pi := by nlinarith [Real.pi_gt_three]
  have e : kk k z w - kk k z' w' = (4 * Real.pi)⁻¹ * ((Real.cos (k * a) - Real.cos (k * b)) / a + Real.cos (k * b) * ((b - a) / (a * b))) := by
    unfold kk; change Real.cos (k * a) / (4 * Real.pi * a) - Real.cos (k * b) / (4 * Real.pi * b) = _
    field_simp; ring
  have h4 : (4 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  constructor
  · rw [e, abs_mul, abs_of_pos (by positivity)]
    have c1 : |Real.cos (k * a) - Real.cos (k * b)| ≤ k * |a - b| := by
      have := Real.abs_cos_sub_cos_le (k * a) (k * b)
      rwa [← mul_sub, abs_mul, abs_of_nonneg hk] at this
    have c2 : |(Real.cos (k * a) - Real.cos (k * b)) / a| ≤ k * |a - b| / g := by
      rw [abs_div, abs_of_pos ha]; gcongr
    have c3 : |Real.cos (k * b) * ((b - a) / (a * b))| ≤ 1 * (|a - b| / g ^ 2) := by
      rw [abs_mul]
      gcongr
      · exact Real.abs_cos_le_one _
      · rw [abs_div, abs_sub_comm, abs_of_pos (mul_pos ha hb), sq]; gcongr
    calc _ ≤ 1 * (k * |a - b| / g + 1 * (|a - b| / g ^ 2)) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add c2 c3)
      _ = (k / g + 1 / g ^ 2) * |a - b| := by ring
      _ ≤ _ := by gcongr
  · unfold kk
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi * dist z w)]
    have := Real.abs_cos_le_one (k * dist z w)
    gcongr
    calc g ≤ a := h1
      _ ≤ 4 * Real.pi * a := le_mul_of_one_le_left ha.le hpi

/-- Lipschitz bound for `J = kk·P + H`. -/
theorem J_lip {k g B : ℝ} (hk : 0 ≤ k) (hg : 0 < g) (hg1 : g ≤ 1) {z w z' w' : E3} (h1 : g ≤ dist z w) (h2 : g ≤ dist z' w')
    {p p' H H' : ℝ} (hp' : |p'| ≤ B) (hp : |p - p'| ≤ B * (dist z z' + dist w w'))
    (hH : |H - H'| ≤ B * (dist z z' + dist w w')) :
    |(kk k z w * p + H) - (kk k z' w' * p' + H')| ≤ B * (k + 3) / g ^ 2 * (dist z z' + dist w w') := by
  obtain ⟨a1, a2⟩ := kk_lip hk hg h1 h2
  set d := dist z z' + dist w w'
  have hd : 0 ≤ d := add_nonneg dist_nonneg dist_nonneg
  have hB : 0 ≤ B := (abs_nonneg _).trans hp'
  have e : (kk k z w * p + H) - (kk k z' w' * p' + H') = kk k z w * (p - p') + (kk k z w - kk k z' w') * p' + (H - H') := by ring
  have g1 : 1 / g ≤ 1 / g ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have g2 : (1 : ℝ) ≤ 1 / g ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  rw [e]
  calc _ ≤ |kk k z w * (p - p')| + |(kk k z w - kk k z' w') * p'| + |H - H'| := by
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 1 / g * (B * d) + (k / g + 1 / g ^ 2) * d * B + B * d := by
        rw [abs_mul, abs_mul]; gcongr
    _ ≤ 1 / g ^ 2 * (B * d) + (k * (1 / g ^ 2) + 1 / g ^ 2) * d * B + 1 / g ^ 2 * (B * d) := by
        have h5 : k / g ≤ k * (1 / g ^ 2) := by rw [div_eq_mul_one_div]; gcongr
        have h6 : B * d ≤ 1 / g ^ 2 * (B * d) := le_mul_of_one_le_left (by positivity) g2
        gcongr
    _ = _ := by ring

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Prof.point_replace
#print axioms PaperVerify.IM8.J_lip
