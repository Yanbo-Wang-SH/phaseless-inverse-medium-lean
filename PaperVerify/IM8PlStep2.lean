import PaperVerify.IM8TraceStep1

/-!
# lem:poles, Step 2: the chain of interpolations

* `interval_interp`: the Lagrange formula with `m+1` equally spaced nodes in `[x₀, x₀+h₀] ⊆ [−a,a]`;
  for `|x| ≤ r′` (`a ≤ r′ < D`),
  `|F(x)| ≤ λ(2e(r′+a)/h₀)^m + DM(r′+a)^{m+1}/((D−a)^{m+1}(D−r′))`, with the two factors of the paper,
  `(2e(r′+a)/h₀)^m` and `D(D−r′)^{−1}((r′+a)/(D−a))^{m+1}`.
* `cos_ge_half`: `|x| ≤ 1 ⇒ cos x ≥ 1/2`.
* **`poles_step2`**: the two branches `F_±(t) = μcos(kt)P(w+te,w) ± 4πtH_*(t)` are `≤ λ` on `[h,2h]` and
  `[−2h,−h]` respectively (`h = n^{−20}`), and each is interpolated to `|t| ≤ 2h`; adding them cancels `H_*`
  (assuming `F₊ + F₋ = 2μcos(kt)P` for real `|t| ≤ 2h`), and one divides by `2μcos(kt)` (`|k|·2h ≤ 1`);
  then `P` is interpolated from `[−2h,2h]` to `|x| ≤ r′` (`r′ = 10ρ`), which gives an explicit bound.
  For the bases in the second interpolation see `IM8PolesRatio` (`nodal_base`, `remainder_base`).
-/

open Metric Set Finset Polynomial

namespace PaperVerify.IM8.PL

theorem eqNode_inj' (x₀ : ℝ) {h₀ : ℝ} (hh : 0 < h₀) {m : ℕ} (hm : 1 ≤ m) :
    Set.InjOn (eqNode x₀ h₀ m) (range (m + 1) : Finset ℕ) := by
  intro i _ j _ hij
  unfold eqNode at hij
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : x₀ + (i : ℝ) * (h₀ / m) = x₀ + (j : ℝ) * (h₀ / m) := Complex.ofReal_injective hij
  have h2 : (0 : ℝ) < h₀ / m := by positivity
  have h3 : (i : ℝ) = j := mul_right_cancel₀ h2.ne' (by linarith)
  exact_mod_cast h3

theorem eqNode_mem (x₀ : ℝ) {h₀ : ℝ} (hh : 0 < h₀) {m : ℕ} (hm : 1 ≤ m) {j : ℕ} (hj : j ≤ m) :
    x₀ ≤ x₀ + j * (h₀ / m) ∧ x₀ + j * (h₀ / m) ≤ x₀ + h₀ := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast hj
  constructor
  · have : (0 : ℝ) ≤ j * (h₀ / m) := by positivity
    linarith
  · have : (j : ℝ) * (h₀ / m) ≤ h₀ := by
      rw [mul_div_assoc', div_le_iff₀ hm0]; nlinarith
    linarith

/-- **Equally spaced interpolation on a general interval**. -/
theorem interval_interp {F : ℂ → ℂ} {D M a rs x₀ h₀ lam : ℝ} {m : ℕ} (hm : 1 ≤ m) (hh : 0 < h₀)
    (hx0 : -a ≤ x₀) (hx1 : x₀ + h₀ ≤ a) (har : a ≤ rs) (hrD : rs < D)
    (hF : DiffContOnCl ℂ F (ball 0 D)) (hM : ∀ z ∈ sphere (0 : ℂ) D, ‖F z‖ ≤ M)
    (hlam : ∀ t : ℝ, x₀ ≤ t → t ≤ x₀ + h₀ → ‖F t‖ ≤ lam) {x : ℂ} (hx : ‖x‖ ≤ rs) :
    ‖F x‖ ≤ lam * (2 * Real.exp 1 * (rs + a) / h₀) ^ m +
      D * M * (rs + a) ^ (m + 1) / ((D - a) ^ (m + 1) * (D - rs)) := by
  set s : Finset ℕ := range (m + 1)
  set v := eqNode x₀ h₀ m
  have hvs : Set.InjOn v s := eqNode_inj' x₀ hh hm
  have hvt : ∀ j ∈ s, v j = ((x₀ + j * (h₀ / m) : ℝ) : ℂ) := fun j _ => rfl
  have hvmem : ∀ j ∈ s, x₀ ≤ x₀ + j * (h₀ / m) ∧ x₀ + j * (h₀ / m) ≤ x₀ + h₀ := fun j hj =>
    eqNode_mem x₀ hh hm (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have hvabs : ∀ j ∈ s, ‖v j‖ ≤ a := by
    intro j hj
    rw [hvt j hj, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := hvmem j hj
    constructor <;> linarith
  have hD : 0 < D := by
    have : 0 ≤ a := by linarith
    linarith
  have hA : ∀ j ∈ s, ‖x - v j‖ ≤ rs + a := fun j hj =>
    (norm_sub_le _ _).trans (add_le_add hx (hvabs j hj))
  have hint := interpolate_bound hm x₀ hh hA (fun j => F (v j)) (lam := lam) (fun j hj => by
      rw [hvt j hj]; exact hlam _ (hvmem j hj).1 (hvmem j hj).2)
  have hcard : #s = m + 1 := card_range _
  have hrem := hermite_remainder hvs ⟨0, mem_range.mpr (Nat.succ_pos m)⟩ hD hF
    (by linarith : (0 : ℝ) < D - a) (by linarith : (0 : ℝ) < D - rs) hM
    (fun z hz i hi => by
      rw [mem_sphere_zero_iff_norm] at hz
      have := norm_sub_norm_le z (v i)
      linarith [hvabs i hi])
    (fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      have := norm_sub_norm_le z x
      linarith)
    (fun i hi => by linarith [hvabs i hi])
    (by linarith) hA
  rw [hcard] at hrem
  calc ‖F x‖ ≤ ‖(Lagrange.interpolate s v fun j => F (v j)).eval x‖ +
        ‖F x - (Lagrange.interpolate s v fun j => F (v j)).eval x‖ := by
        have := norm_add_le ((Lagrange.interpolate s v fun j => F (v j)).eval x)
          (F x - (Lagrange.interpolate s v fun j => F (v j)).eval x)
        simpa using this
    _ ≤ _ := add_le_add hint hrem

theorem cos_ge_half {x : ℝ} (hx : |x| ≤ 1) : 1 / 2 ≤ Real.cos x := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  have : x ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  linarith

/-- **lem:poles, Step 2** (explicit bound from interpolation, cancellation and a second interpolation). -/
theorem poles_step2 {Fp Fm P : ℂ → ℂ} {D1 M1 D2 M2 h lam mu k rs : ℝ} {m1 m2 : ℕ}
    (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2) (hh : 0 < h) (hmu : 0 < mu) (hD1 : 2 * h < D1)
    (hFp : DiffContOnCl ℂ Fp (ball 0 D1)) (hFm : DiffContOnCl ℂ Fm (ball 0 D1))
    (hMp : ∀ z ∈ sphere (0 : ℂ) D1, ‖Fp z‖ ≤ M1) (hMm : ∀ z ∈ sphere (0 : ℂ) D1, ‖Fm z‖ ≤ M1)
    (hdp : ∀ t : ℝ, h ≤ t → t ≤ 2 * h → ‖Fp t‖ ≤ lam)
    (hdm : ∀ t : ℝ, -(2 * h) ≤ t → t ≤ -h → ‖Fm t‖ ≤ lam)
    (hsum : ∀ t : ℝ, |t| ≤ 2 * h → Fp t + Fm t = ((2 * mu * Real.cos (k * t) : ℝ) : ℂ) * P t)
    (hk : |k| * (2 * h) ≤ 1)
    (hP : DiffContOnCl ℂ P (ball 0 D2)) (hM2 : ∀ z ∈ sphere (0 : ℂ) D2, ‖P z‖ ≤ M2)
    (h2rs : 2 * h ≤ rs) (hrsD : rs < D2) (x : ℝ) (hx : |x| ≤ rs) :
    ‖P x‖ ≤ (2 * (lam * (2 * Real.exp 1 * (2 * h + 2 * h) / h) ^ m1 +
          D1 * M1 * (2 * h + 2 * h) ^ (m1 + 1) / ((D1 - 2 * h) ^ (m1 + 1) * (D1 - 2 * h))) / mu) *
        (2 * Real.exp 1 * (rs + 2 * h) / (2 * (2 * h))) ^ m2 +
      D2 * M2 * (rs + 2 * h) ^ (m2 + 1) / ((D2 - 2 * h) ^ (m2 + 1) * (D2 - rs)) := by
  set B1 := lam * (2 * Real.exp 1 * (2 * h + 2 * h) / h) ^ m1 +
    D1 * M1 * (2 * h + 2 * h) ^ (m1 + 1) / ((D1 - 2 * h) ^ (m1 + 1) * (D1 - 2 * h)) with hB1
  -- interpolate each branch to |t| ≤ 2h
  have hbp : ∀ t : ℝ, |t| ≤ 2 * h → ‖Fp t‖ ≤ B1 := by
    intro t ht
    exact interval_interp (a := 2 * h) (rs := 2 * h) (x₀ := h) hm1 hh (by linarith) (by linarith)
      le_rfl hD1 hFp hMp (fun s h1 h2 => hdp s h1 (by linarith))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht)
  have hbm : ∀ t : ℝ, |t| ≤ 2 * h → ‖Fm t‖ ≤ B1 := by
    intro t ht
    exact interval_interp (a := 2 * h) (rs := 2 * h) (x₀ := -(2 * h)) hm1 hh le_rfl (by linarith)
      le_rfl hD1 hFm hMm (fun s h1 h2 => hdm s h1 (by linarith))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht)
  -- add to cancel H_*, then divide by 2μcos(kt)
  have hPreal : ∀ t : ℝ, |t| ≤ 2 * h → ‖P t‖ ≤ 2 * B1 / mu := by
    intro t ht
    have hc : 1 / 2 ≤ Real.cos (k * t) := by
      apply cos_ge_half
      rw [abs_mul]
      calc |k| * |t| ≤ |k| * (2 * h) := mul_le_mul_of_nonneg_left ht (abs_nonneg k)
        _ ≤ 1 := hk
    have hpos : 0 < 2 * mu * Real.cos (k * t) := by positivity
    have heq := hsum t ht
    have hn : ‖Fp t + Fm t‖ = 2 * mu * Real.cos (k * t) * ‖P t‖ := by
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hle : ‖Fp t + Fm t‖ ≤ 2 * B1 := by
      have := norm_add_le (Fp t) (Fm t)
      linarith [hbp t ht, hbm t ht]
    have h1 : mu * ‖P t‖ ≤ 2 * B1 := by
      have : mu * ‖P t‖ ≤ 2 * mu * Real.cos (k * t) * ‖P t‖ := by
        have := norm_nonneg (P t)
        nlinarith [mul_nonneg (mul_nonneg hmu.le this) (sub_nonneg.mpr hc)]
      linarith
    rw [le_div_iff₀ hmu]; linarith
  -- interpolate again to |x| ≤ r′
  exact radial_interp (h := 2 * h) hm2 (by linarith) h2rs hrsD hP hM2 hPreal x hx

end PaperVerify.IM8.PL

#print axioms PaperVerify.IM8.PL.interval_interp
#print axioms PaperVerify.IM8.PL.poles_step2
