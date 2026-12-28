import PaperVerify.IM8DcMov
import PaperVerify.IM8Polarize

/-!
# Second order jets and derivatives along lines

* `Jt2 g a b c`: `g τ = a + τb + τ²c + o(τ²)` (`τ → 0`); uniqueness, linearity, bilinear products;
* `line_jet`: `G` of class `C²` at `x₀` ⇒ the jet of `τ ↦ G(x₀+τd)` is `(G x₀, DG d, ½D²G(d,d))`, and it agrees
  with `deriv` and `deriv²`;
* **`ball_jet`**: bounds `K h^{-j}` for the first and second derivatives along segments in the ball give, by
  polarization, bounds in every unit direction (boundary points included);
* **`frame_proj`**: `det⟨a_j, f_i⟩` with row `i₀` replaced by an arbitrary unit vector `x` equals `c` times the
  determinant for some orthonormal frame, `0 ≤ c ≤ 1`, simultaneously for all column families `a`.
-/

open Filter Asymptotics Topology

namespace PaperVerify.IM8

section jet
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Jt2 (g : ℝ → E) (a b c : E) : Prop := (fun τ => g τ - (a + τ • b + τ ^ 2 • c)) =o[𝓝 0] fun τ : ℝ => τ ^ 2

theorem Jt2.add {g h : ℝ → E} {a b c a' b' c' : E} (hg : Jt2 g a b c) (hh : Jt2 h a' b' c') : Jt2 (fun τ => g τ + h τ) (a + a') (b + b') (c + c') := by
  refine (IsLittleO.add hg hh).congr_left fun τ => ?_
  simp only [smul_add]; abel

theorem Jt2.clm (L : E →L[ℝ] F) {g : ℝ → E} {a b c : E} (hg : Jt2 g a b c) : Jt2 (fun τ => L (g τ)) (L a) (L b) (L c) := by
  refine ((L.isBigO_comp _ _).trans_isLittleO hg).congr_left fun τ => ?_
  simp only [map_sub, map_add, map_smul]

theorem Jt2.const (a : E) : Jt2 (fun _ => a) a 0 0 := by
  refine (isLittleO_zero _ _).congr_left fun τ => ?_
  simp

theorem Jt2.sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → E} {a b c : ι → E} (h : ∀ i, Jt2 (g i) (a i) (b i) (c i)) :
    Jt2 (fun τ => ∑ i ∈ s, g i τ) (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Jt2.const (0 : E)
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem Jt2.congr {g h : ℝ → E} {a b c : E} (hg : Jt2 g a b c) (e : ∀ τ, h τ = g τ) : Jt2 h a b c := by
  have : h = g := funext e
  rw [this]; exact hg

theorem Jt2.congr' {g h : ℝ → E} {a b c : E} (hg : Jt2 g a b c) (e : ∀ᶠ τ in 𝓝 (0 : ℝ), h τ = g τ) : Jt2 h a b c := by
  refine IsLittleO.congr' hg ?_ EventuallyEq.rfl
  filter_upwards [e] with τ hτ
  rw [hτ]

theorem Jt2.of_big {g : ℝ → E} {a b c : E} {C : ℝ} (h : ∀ᶠ τ in 𝓝 (0 : ℝ), ‖g τ - (a + τ • b + τ ^ 2 • c)‖ ≤ C * |τ| ^ 3) : Jt2 g a b c := by
  have h1 : (fun τ => g τ - (a + τ • b + τ ^ 2 • c)) =O[𝓝 0] fun τ : ℝ => τ ^ 3 := by
    refine IsBigO.of_bound C ?_
    filter_upwards [h] with τ hτ
    rw [norm_pow, Real.norm_eq_abs]; exact hτ
  refine h1.trans_isLittleO ?_
  exact isLittleO_pow_pow (by norm_num)

theorem Jt2.uniq {g : ℝ → E} {a b c a' b' c' : E} (h : Jt2 g a b c) (h' : Jt2 g a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  -- the difference `A + τB + τ²D = o(τ²)`
  obtain ⟨A, hA⟩ : ∃ A, A = a' - a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = b' - b := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = c' - c := ⟨_, rfl⟩
  have h1 : (fun τ : ℝ => A + τ • B + τ ^ 2 • D) =o[𝓝 0] fun τ : ℝ => τ ^ 2 := by
    refine (IsLittleO.sub h h').congr_left fun τ => ?_
    rw [hA, hB, hD]; simp only [smul_sub]; abel
  have t0 : Tendsto (fun τ : ℝ => τ) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hA0 : A = 0 := by
    have h2 : Tendsto (fun τ : ℝ => A + τ • B + τ ^ 2 • D) (𝓝 0) (𝓝 0) := by
      refine h1.trans_tendsto ?_
      have : Continuous fun τ : ℝ => τ ^ 2 := by fun_prop
      simpa using this.tendsto 0
    have h3 : Tendsto (fun τ : ℝ => A + τ • B + τ ^ 2 • D) (𝓝 0) (𝓝 A) := by
      have : Continuous fun τ : ℝ => A + τ • B + τ ^ 2 • D := by fun_prop
      simpa using this.tendsto 0
    exact tendsto_nhds_unique h3 h2
  have hB0 : B = 0 := by
    have h2 : (fun τ : ℝ => τ • (B + τ • D)) =o[𝓝 0] fun τ : ℝ => τ ^ 2 := h1.congr_left fun τ => by
      rw [hA0, zero_add, smul_add, smul_smul, pow_two]
    have h3 : (fun τ : ℝ => τ • (B + τ • D)) =o[𝓝 0] fun τ : ℝ => τ := h2.trans_isBigO (by
      refine (isLittleO_pow_id (𝕜 := ℝ) (by norm_num : 1 < 2)).isBigO)
    have h4 : Tendsto (fun τ : ℝ => B + τ • D) (𝓝[≠] 0) (𝓝 0) := by
      have := (isLittleO_iff_tendsto_smul B D).mp h3
      exact this
    have h5 : Tendsto (fun τ : ℝ => B + τ • D) (𝓝[≠] 0) (𝓝 B) := by
      have : Continuous fun τ : ℝ => B + τ • D := by fun_prop
      have h6 := this.tendsto 0
      simp only [zero_smul, add_zero] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h5 h4
  have hD0 : D = 0 := by
    have h2 : (fun τ : ℝ => τ ^ 2 • D) =o[𝓝 0] fun τ : ℝ => τ ^ 2 := h1.congr_left fun τ => by rw [hA0, hB0, zero_add, smul_zero, zero_add]
    by_contra hne
    have hn : 0 < ‖D‖ := norm_pos_iff.mpr hne
    have h3 := (isLittleO_iff.mp h2) (half_pos hn)
    obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.mp h3
    have h5 := h4 (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    rw [norm_smul] at h5
    have h6 : 0 < ‖(ε / 2) ^ 2‖ := norm_pos_iff.mpr (by positivity)
    have h7 : ‖D‖ ≤ ‖D‖ / 2 := le_of_mul_le_mul_left (by linarith) h6
    linarith
  exact ⟨(sub_eq_zero.mp (hA ▸ hA0)).symm, (sub_eq_zero.mp (hB ▸ hB0)).symm, (sub_eq_zero.mp (hD ▸ hD0)).symm⟩
where
  isLittleO_iff_tendsto_smul (B D : E) : ((fun τ : ℝ => τ • (B + τ • D)) =o[𝓝 0] fun τ : ℝ => τ) ↔ Tendsto (fun τ : ℝ => B + τ • D) (𝓝[≠] 0) (𝓝 0) := by
    constructor
    · intro h
      have h1 : (fun τ : ℝ => τ • (B + τ • D)) =o[𝓝[≠] 0] fun τ : ℝ => τ := h.mono nhdsWithin_le_nhds
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(isLittleO_iff.mp h1) (half_pos hε), self_mem_nhdsWithin] with τ h2 h3
      have h4 : 0 < ‖τ‖ := norm_pos_iff.mpr h3
      rw [norm_smul, mul_comm (ε / 2)] at h2
      rw [dist_zero_right]
      have := le_of_mul_le_mul_left h2 h4
      linarith
    · intro h
      rw [isLittleO_iff]
      intro c hc
      rw [Metric.tendsto_nhds] at h
      have h1 := h c hc
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with τ h2
      by_cases h3 : τ = 0
      · rw [h3]; simp
      · have h4 := h2 h3
        rw [dist_zero_right] at h4
        rw [norm_smul, mul_comm c]; gcongr

theorem Jt2.bil (L : E →L[ℝ] F →L[ℝ] G) {g : ℝ → E} {h : ℝ → F} {a b c : E} {a' b' c' : F} (hg : Jt2 g a b c) (hh : Jt2 h a' b' c') :
    Jt2 (fun τ => L (g τ) (h τ)) (L a a') (L a b' + L b a') (L a c' + L b b' + L c a') := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ → E, ∀ τ, P τ = a + τ • b + τ ^ 2 • c := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → F, ∀ τ, Q τ = a' + τ • b' + τ ^ 2 • c' := ⟨_, fun _ => rfl⟩
  have hPc : Continuous P := by rw [show P = fun τ => a + τ • b + τ ^ 2 • c from funext hP]; fun_prop
  have hQc : Continuous Q := by rw [show Q = fun τ => a' + τ • b' + τ ^ 2 • c' from funext hQ]; fun_prop
  have hg' : (fun τ => g τ - P τ) =o[𝓝 0] fun τ : ℝ => τ ^ 2 := hg.congr_left fun τ => by rw [hP]
  have hh' : (fun τ => h τ - Q τ) =o[𝓝 0] fun τ : ℝ => τ ^ 2 := hh.congr_left fun τ => by rw [hQ]
  have b1 : P =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := (hPc.tendsto 0).isBigO_one ℝ
  have b2 : Q =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := (hQc.tendsto 0).isBigO_one ℝ
  have o1 : (fun τ : ℝ => τ ^ 2) =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
    have : Continuous fun τ : ℝ => τ ^ 2 := by fun_prop
    exact (this.tendsto 0).isBigO_one ℝ
  have key : ∀ {u : ℝ → E} {w : ℝ → F}, (fun τ => L (u τ) (w τ)) =O[𝓝 0] fun τ => ‖u τ‖ * ‖w τ‖ := fun {u w} =>
    IsBigO.of_bound ‖L‖ (Eventually.of_forall fun τ => by
      rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]; exact L.le_opNorm₂ _ _)
  have t1 : (fun τ => L (g τ - P τ) (h τ - Q τ)) =o[𝓝 0] fun τ : ℝ => τ ^ 2 := by
    refine key.trans_isLittleO ?_
    have := hg'.norm_left.mul_isBigO (hh'.norm_left.isBigO.trans o1)
    simpa using this
  have t2 : (fun τ => L (g τ - P τ) (Q τ)) =o[𝓝 0] fun τ : ℝ => τ ^ 2 := by
    refine key.trans_isLittleO ?_
    have := hg'.norm_left.mul_isBigO b2.norm_left
    simpa using this
  have t3 : (fun τ => L (P τ) (h τ - Q τ)) =o[𝓝 0] fun τ : ℝ => τ ^ 2 := by
    refine key.trans_isLittleO ?_
    have := b1.norm_left.mul_isLittleO hh'.norm_left
    simpa using this
  have t4 : (fun τ : ℝ => τ ^ 3 • (L b c' + L c b' + τ • L c c')) =o[𝓝 0] fun τ : ℝ => τ ^ 2 := by
    have hc : Continuous fun τ : ℝ => L b c' + L c b' + τ • L c c' := by fun_prop
    have h1 := (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 3)).smul_isBigO ((hc.tendsto 0).isBigO_one ℝ)
    simpa using h1
  refine (((t1.add t2).add t3).add t4).congr_left fun τ => ?_
  have e : L (g τ - P τ) (h τ - Q τ) + L (g τ - P τ) (Q τ) + L (P τ) (h τ - Q τ) = L (g τ) (h τ) - L (P τ) (Q τ) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]; abel
  rw [e, hP, hQ]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  module

/-- Twice differentiable ⇒ jet. -/
theorem Jt2.of_deriv {g : ℝ → E} (h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), DifferentiableAt ℝ g τ) (h2 : DifferentiableAt ℝ (deriv g) 0) :
    Jt2 g (g 0) (deriv g 0) ((1 / 2 : ℝ) • deriv (deriv g) 0) := by
  obtain ⟨b, hb⟩ : ∃ b, b = deriv g 0 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = deriv (deriv g) 0 := ⟨_, rfl⟩
  rw [← hb, ← hc]
  have h3 := h2.hasDerivAt.isLittleO
  rw [Jt2, isLittleO_iff]
  intro ε hε
  have h4 := (isLittleO_iff.mp h3) hε
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.mp (h1.and h4)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with τ hτ
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hτ
  obtain ⟨p, hp⟩ : ∃ p : ℝ → E, ∀ t, p t = g t - (g 0 + t • b + t ^ 2 • ((1 / 2 : ℝ) • c)) := ⟨_, fun _ => rfl⟩
  have hd : ∀ t ∈ Metric.closedBall (0 : ℝ) |τ|, HasDerivAt p (deriv g t - (b + t • c)) t := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    have a1 := (h5 (y := t) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)).1.hasDerivAt
    have a2 : HasDerivAt (fun t : ℝ => g 0 + t • b + t ^ 2 • ((1 / 2 : ℝ) • c)) (b + t • c) t := by
      have e1 := (hasDerivAt_id t).smul_const b
      have e2 := (hasDerivAt_pow 2 t).smul_const ((1 / 2 : ℝ) • c)
      have e3 := (e1.const_add (g 0)).add e2
      refine HasDerivAt.congr_deriv e3 ?_
      rw [one_smul, smul_smul]; congr 2; push_cast; ring
    rw [show p = fun t => g t - (g 0 + t • b + t ^ 2 • ((1 / 2 : ℝ) • c)) from funext hp]
    exact a1.sub a2
  have hbd : ∀ t ∈ Metric.closedBall (0 : ℝ) |τ|, ‖deriv p t‖ ≤ ε * |τ| := by
    intro t ht
    rw [(hd t ht).deriv]
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    have a1 := (h5 (y := t) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)).2
    rw [sub_zero, ← hb, ← hc, Real.norm_eq_abs, sub_sub] at a1
    exact a1.trans (by gcongr)
  have h6 := Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hd t ht).differentiableAt) hbd (convex_closedBall _ _)
    (Metric.mem_closedBall_self (abs_nonneg τ)) (y := τ) (by rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs])
  have h7 : p 0 = 0 := by rw [hp]; simp
  rw [h7, sub_zero, sub_zero, hp, Real.norm_eq_abs] at h6
  rw [norm_pow, Real.norm_eq_abs]
  exact h6.trans (le_of_eq (by ring))

/-- Along a line. -/
theorem line_derivs {H : E → F} {x0 : E} (hH : ContDiffAt ℝ 2 H x0) (d : E) :
    (∀ᶠ τ in 𝓝 (0 : ℝ), HasDerivAt (fun τ : ℝ => H (x0 + τ • d)) (fderiv ℝ H (x0 + τ • d) d) τ) ∧
      HasDerivAt (deriv fun τ : ℝ => H (x0 + τ • d)) (fderiv ℝ (fderiv ℝ H) x0 d d) 0 := by
  have hl : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => x0 + τ • d) d τ := fun τ => by
    have := ((hasDerivAt_id τ).smul_const d).const_add x0
    simpa using this
  have hc : Tendsto (fun τ : ℝ => x0 + τ • d) (𝓝 0) (𝓝 x0) := by
    have : Continuous fun τ : ℝ => x0 + τ • d := by fun_prop
    simpa using this.tendsto 0
  have h1 : ∀ᶠ x in 𝓝 x0, DifferentiableAt ℝ H x := by
    filter_upwards [hH.eventually (by simp)] with x hx
    exact hx.differentiableAt (by norm_num)
  have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), HasDerivAt (fun τ : ℝ => H (x0 + τ • d)) (fderiv ℝ H (x0 + τ • d) d) τ := by
    filter_upwards [hc.eventually h1] with τ hτ
    exact hτ.hasFDerivAt.comp_hasDerivAt τ (hl τ)
  refine ⟨h2, ?_⟩
  have h3 : DifferentiableAt ℝ (fderiv ℝ H) x0 := (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h4 : HasDerivAt (fun τ : ℝ => fderiv ℝ H (x0 + τ • d)) (fderiv ℝ (fderiv ℝ H) x0 d) 0 := by
    have h5 : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) x0) (x0 + (0 : ℝ) • d) := by rw [zero_smul, add_zero]; exact h3.hasFDerivAt
    exact h5.comp_hasDerivAt (0 : ℝ) (hl 0)
  have h5 : HasDerivAt (fun τ : ℝ => fderiv ℝ H (x0 + τ • d) d) (fderiv ℝ (fderiv ℝ H) x0 d d) 0 := by
    have := h4.clm_apply (hasDerivAt_const (0 : ℝ) d)
    simpa using this
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [h2] with τ hτ
  exact hτ.deriv

theorem line_jet {H : E → F} {x0 : E} (hH : ContDiffAt ℝ 2 H x0) (d : E) :
    Jt2 (fun τ : ℝ => H (x0 + τ • d)) (H x0) (fderiv ℝ H x0 d) ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ H) x0 d d) ∧
      deriv (fun τ : ℝ => H (x0 + τ • d)) 0 = fderiv ℝ H x0 d ∧ deriv (deriv fun τ : ℝ => H (x0 + τ • d)) 0 = fderiv ℝ (fderiv ℝ H) x0 d d := by
  obtain ⟨h1, h2⟩ := line_derivs hH d
  have h3 : deriv (fun τ : ℝ => H (x0 + τ • d)) 0 = fderiv ℝ H x0 d := by
    have := h1.self_of_nhds.deriv
    rwa [zero_smul, add_zero] at this
  refine ⟨?_, h3, h2.deriv⟩
  have h4 := Jt2.of_deriv (h1.mono fun τ hτ => hτ.differentiableAt) h2.differentiableAt
  rw [h3, h2.deriv, zero_smul, add_zero] at h4
  exact h4

/-- **Derivative bounds on segments in the ball ⇒ bounds in every unit direction**. -/
theorem ball_jet {H : E → ℝ} {v : E} (hH : ContDiffAt ℝ 2 H v) {R K : ℝ} (hR : 0 < R) (hR1 : R ≤ 1 / 2) (hK : 0 ≤ K) (hv : ‖v‖ ≤ R)
    (hs : ∀ (e : E) (h : ℝ), ‖e‖ = 1 → 0 < h → h ≤ 1 → (∀ u ∈ Set.Icc (0 : ℝ) h, ‖v + u • e‖ ≤ R) →
      |deriv (fun τ : ℝ => H (v + τ • e)) 0| ≤ K * h⁻¹ ∧ |deriv (deriv fun τ : ℝ => H (v + τ • e)) 0| ≤ K * (h⁻¹) ^ 2) (f : E) :
    |fderiv ℝ H v f| ≤ 2 * K / R * ‖f‖ ∧ |(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ H) v f f| ≤ 4 * K / R ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] ℝ, L = fderiv ℝ H v := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, B = fderiv ℝ (fderiv ℝ H) v := ⟨_, rfl⟩
  rw [← hL, ← hB]
  have hs' : ∀ (e : E) (h : ℝ), ‖e‖ = 1 → 0 < h → h ≤ 1 → (∀ u ∈ Set.Icc (0 : ℝ) h, ‖v + u • e‖ ≤ R) → |L e| ≤ K * h⁻¹ ∧ |B e e| ≤ K * (h⁻¹) ^ 2 := by
    intro e h h1 h2 h3 h4
    obtain ⟨-, a1, a2⟩ := line_jet hH e
    rw [hL, hB, ← a1, ← a2]; exact hs e h h1 h2 h3 h4
  have key : ∀ b : E, (∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ‖v + τ • b‖ ≤ R) → |L b| ≤ K ∧ |B b b| ≤ K := by
    intro b hb
    rcases eq_or_ne b 0 with rfl | hb0
    · simp [hK]
    have hn : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    have hb1 : ‖b‖ ≤ 1 := by
      have h1 := hb 1 zero_le_one le_rfl
      rw [one_smul] at h1
      have h2 := norm_sub_le (v + b) v
      rw [add_sub_cancel_left] at h2; linarith
    obtain ⟨e, he⟩ : ∃ e, e = ‖b‖⁻¹ • b := ⟨_, rfl⟩
    have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hbe : b = ‖b‖ • e := by rw [he, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    obtain ⟨a1, a2⟩ := hs' e ‖b‖ he1 hn hb1 fun u hu => by
      have := hb (u / ‖b‖) (div_nonneg hu.1 hn.le) ((div_le_one hn).mpr hu.2)
      rwa [show u • e = (u / ‖b‖) • b by rw [he, smul_smul, div_eq_mul_inv]]
    constructor
    · rw [hbe, map_smul, smul_eq_mul, abs_mul, abs_of_pos hn]
      calc ‖b‖ * |L e| ≤ ‖b‖ * (K * ‖b‖⁻¹) := by gcongr
        _ = K := by field_simp
    · have : B b b = ‖b‖ ^ 2 * B e e := by
        conv_lhs => rw [hbe]
        rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      rw [this, abs_mul, abs_of_pos (by positivity)]
      calc ‖b‖ ^ 2 * |B e e| ≤ ‖b‖ ^ 2 * (K * (‖b‖⁻¹) ^ 2) := by gcongr
        _ = K := by field_simp
  have hunit : ∀ e : E, ‖e‖ = 1 → |L e| ≤ 2 * K / R ∧ |(1 / 2 : ℝ) • B e e| ≤ 4 * K / R ^ 2 := by
    intro e he
    have hσ : ∀ σ : ℝ, σ = 1 ∨ σ = -1 ∨ σ = 0 → |σ| ≤ 1 := by rintro σ (h | h | h) <;> rw [h] <;> norm_num
    have hb : ∀ σ : ℝ, σ = 1 ∨ σ = -1 ∨ σ = 0 → |L (-v + (σ * R / 2) • e)| ≤ K ∧ |B (-v + (σ * R / 2) • e) (-v + (σ * R / 2) • e)| ≤ K :=
      fun σ h => key _ fun τ h0 h1 => seg_in_ball hv he h0 h1 σ (hσ σ h)
    obtain ⟨c1, c2⟩ := polar_bounds L B v e (R := R) (K₁ := K) (K₂ := K) (fun σ h => (hb σ (by tauto)).1) (fun σ h => (hb σ h).2)
    rw [norm_smul, Real.norm_of_nonneg hR.le, Real.norm_eq_abs] at c1
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ R ^ 2 / 2), Real.norm_eq_abs] at c2
    constructor
    · rw [le_div_iff₀ hR]; linarith
    · rw [le_div_iff₀ (by positivity), smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  obtain ⟨e, he⟩ : ∃ e, e = ‖f‖⁻¹ • f := ⟨_, rfl⟩
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hfe : f = ‖f‖ • e := by rw [he, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  obtain ⟨a1, a2⟩ := hunit e he1
  constructor
  · have : L f = ‖f‖ * L e := by conv_lhs => rw [hfe]
                                 rw [map_smul, smul_eq_mul]
    rw [this, abs_mul, abs_of_pos hn, mul_comm]; gcongr
  · have : (1 / 2 : ℝ) • B f f = ‖f‖ ^ 2 * ((1 / 2 : ℝ) • B e e) := by
      conv_lhs => rw [hfe]
      rw [map_smul, map_smul, ContinuousLinearMap.smul_apply]; simp only [smul_eq_mul]; ring
    rw [this, abs_mul, abs_of_pos (by positivity), mul_comm]; gcongr

end jet

section fr
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The frame determinant after replacing one row**. -/
theorem frame_proj {k : ℕ} {e : Fin k → E} (he : Orthonormal ℝ e) (i0 : Fin k) (x : E) : ∃ (c : ℝ) (f : Fin k → E), 0 ≤ c ∧ c ≤ ‖x‖ ∧ Orthonormal ℝ f ∧
    ∀ a : Fin k → E, (frM a (Function.update e i0 x)).det = c * (frM a f).det := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : E, S = ∑ i ∈ Finset.univ.erase i0, inner ℝ (e i) x • e i := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = x - S := ⟨_, rfl⟩
  have hS0 : ∀ i, inner ℝ (e i) S = if i = i0 then 0 else inner ℝ (e i) x := by
    intro i
    rw [hS, inner_sum]
    simp only [real_inner_smul_right, orthonormal_iff_ite.mp he, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp [ite_not]
  have hxe : ∀ i, i ≠ i0 → inner ℝ x' (e i) = (0 : ℝ) := fun i hi => by
    rw [real_inner_comm, hx', inner_sub_right, hS0, ite_eq_right hi, sub_self]
  have hx'S : inner ℝ x' S = (0 : ℝ) := by
    rw [hS, inner_sum]; refine Finset.sum_eq_zero fun i hi => ?_
    rw [real_inner_smul_right, hxe i (Finset.ne_of_mem_erase hi), mul_zero]
  have hn : ‖x'‖ ≤ ‖x‖ := by
    have h1 : x = x' + S := by rw [hx']; abel
    have h2 : ‖x‖ ^ 2 = ‖x'‖ ^ 2 + ‖S‖ ^ 2 := by
      conv_lhs => rw [h1]
      rw [norm_add_sq_real, hx'S]; ring
    exact le_of_sq_le_sq (by rw [h2]; nlinarith [sq_nonneg ‖S‖]) (norm_nonneg _)
  -- the determinant depends only on `x'`
  have hdet : ∀ a : Fin k → E, (frM a (Function.update e i0 x)).det = (frM a (Function.update e i0 x')).det := by
    intro a
    have h1 : ∀ y, (frM a (Function.update e i0 y)).det = inner ℝ (∑ j, cc 1 e i0 a j • a j) y := fun y => by rw [cc_inner, one_mul]
    have h2 : inner ℝ (∑ j, cc 1 e i0 a j • a j) S = (0 : ℝ) := by
      rw [hS, inner_sum]; refine Finset.sum_eq_zero fun i hi => ?_
      rw [real_inner_smul_right, ← h1, frM_dup e (Finset.ne_of_mem_erase hi), mul_zero]
    rw [h1, h1, hx', inner_sub_right, h2, sub_zero]
  rcases eq_or_ne x' 0 with h0 | h0
  · refine ⟨0, e, le_rfl, norm_nonneg _, he, fun a => ?_⟩
    rw [hdet, h0, zero_mul]
    refine Matrix.det_eq_zero_of_row_eq_zero i0 fun j => ?_
    rw [frM, Matrix.of_apply, Function.update_self, inner_zero_right]
  have hn0 : 0 < ‖x'‖ := norm_pos_iff.mpr h0
  obtain ⟨y, hy⟩ : ∃ y, y = ‖x'‖⁻¹ • x' := ⟨_, rfl⟩
  have hy1 : ‖y‖ = 1 := by rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']
  have hye : ∀ i, i ≠ i0 → inner ℝ y (e i) = (0 : ℝ) := fun i hi => by rw [hy, real_inner_smul_left, hxe i hi, mul_zero]
  have ho : Orthonormal ℝ (Function.update e i0 y) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i = i0 <;> by_cases hj : j = i0
    · subst hi; subst hj; rw [Function.update_self, real_inner_self_eq_norm_sq, hy1, ite_eq_left rfl]; norm_num
    · subst hi; rw [Function.update_self, Function.update_of_ne hj, hye j hj, ite_eq_right (Ne.symm hj)]
    · subst hj; rw [Function.update_self, Function.update_of_ne hi, real_inner_comm, hye i hi, ite_eq_right hi]
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact orthonormal_iff_ite.mp he i j
  refine ⟨‖x'‖, _, norm_nonneg _, hn, ho, fun a => ?_⟩
  have h1 : ∀ y, (frM a (Function.update e i0 y)).det = inner ℝ (∑ j, cc 1 e i0 a j • a j) y := fun y => by rw [cc_inner, one_mul]
  rw [hdet, h1, h1, hy, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]

end fr

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Jt2.uniq
#print axioms PaperVerify.IM8.Jt2.bil
#print axioms PaperVerify.IM8.ball_jet
#print axioms PaperVerify.IM8.frame_proj
