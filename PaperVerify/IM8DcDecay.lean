import PaperVerify.IM8DcMove2

/-!
# lem:decay (high angular orders)

* `outer_out`: the outer potential acts only on `|x| ≥ R/2`; `mult_sym`, `mult_real`;
* **`lem_decay`**: at a point of large volume with `‖𝒜c‖ = 1`, for a real unit vector `a` supported in the inner
  orders `≥ l`, `P = 𝖲 Re(ZC₀(c)Zᵗ)𝖲ᵗ` satisfies
  `|aᵗPa| ≤ Cn^{N}β^{-1}R_v^{-2}e^{3p₄+3p₆}(1/4)^l` (`E₁₂E₄₆e^{-c l}` in the paper).
-/

open MeasureTheory Metric Set Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

namespace PaperVerify.IM8

theorem pn {p q : Type*} [Fintype p] [Fintype q] (y : EuclideanSpace ℝ (p × q)) : ‖y‖ = ‖(Matrix.of fun i j => y (i, j) : Matrix p q ℝ)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [fsn, fs, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [Matrix.of_apply, Real.norm_eq_abs, sq_abs]

namespace FM

section mult
variable {R : ℝ} {T : XR R →L[ℂ] XR R} {q : E3 → ℝ} (h : ∀ f, (T f : E3 → ℂ) =ᵐ[muR R] fun x => (q x : ℂ) * (f : E3 → ℂ) x)
include h

theorem mult_sym (f g : XR R) : pair (muR R) (T f) g = pair (muR R) f (T g) := by
  rw [pair_apply, pair_apply]
  refine integral_congr_ae ?_
  filter_upwards [h f, h g] with x h1 h2
  rw [h1, h2]; ring

theorem mult_real (f : XR R) : T (star f) = star (T f) := by
  apply Lp.ext
  filter_upwards [h (star f), star_ae (T f), h f, star_ae f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_mul, Complex.conj_ofReal]

theorem mult_out (hq : ∀ x, ‖x‖ < R / 2 → q x = 0) : OutK T := by
  intro f
  filter_upwards [h f] with x h1 h2
  rw [h1, hq x h2, Complex.ofReal_zero, zero_mul]
end mult

theorem outer_facts (F : FM) (Φ : Prof) {s : ℝ} (hs : 3 / 2 < s) (C₀ : ℝ) (a : ℕ) : ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ n ≥ 8, ∀ (l0 : ℕ) (p1 p2 p23 p28 p4 p5 p6 : ℝ),
    Scl Kr n l0 p1 p2 p23 p28 p4 p5 p6 → 0 ≤ p28 → ∀ N₁ N₂ : Finset E3, Net F.R C₀ a n N₁ N₂ → ∀ (K Kb : XR F.R →L[ℂ] XR F.R) (v : E3 → ℝ), KB F Kb →
    Outer F Φ s N₁ N₂ p4 p6 K Kb v → (∀ x, ‖x‖ < F.R / 2 → v x = 0) →
    OutK (K - Kb) ∧ (∀ p q, pair (muR F.R) (K p) q = pair (muR F.R) p (K q)) ∧ ∀ p, K (star p) = star (K p) := by
  classical
  have hR := F.hR
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = nuP s := ⟨_, rfl⟩
  have hν : 0 < ν := by rw [hνd]; unfold nuP; have : 0 < s + 3 := by linarith
                        positivity
  refine ⟨(1 + |Real.log (F.R / 8)|) / ν, by positivity, fun n hn8 l0 p1 p2 p23 p28 p4 p5 p6 hS hp28 N₁ N₂ HN K Kb v hKb hO hv => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  obtain ⟨𝒩, h𝒩⟩ : ∃ 𝒩 : Finset E3, 𝒩 = (by classical exact N₁ ∪ N₂ : Finset E3) := ⟨_, rfl⟩
  have hmem : ∀ w, w ∈ 𝒩 ↔ w ∈ N₁ ∨ w ∈ N₂ := fun w => by rw [h𝒩]; exact Finset.mem_union
  have hrR : Real.exp (-(ν * p4)) ≤ F.R / 8 / n := by
    have h2 : (1 + |Real.log (F.R / 8)|) * (1 + Real.log n) ≤ ν * p4 := by
      have h1 := hS.h4
      rw [div_mul_eq_mul_div, div_le_iff₀ hν] at h1
      calc _ ≤ (1 + |Real.log (F.R / 8)|) * (1 + p28 + Real.log n) := by gcongr; linarith
        _ ≤ p4 * ν := h1
        _ = _ := mul_comm _ _
    have h3 : F.R / 8 / n = Real.exp (Real.log (F.R / 8) - Real.log n) := by
      rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log hn0]
    rw [h3]; apply Real.exp_le_exp.mpr
    have h4 := neg_abs_le (Real.log (F.R / 8))
    have h5 : 0 ≤ |Real.log (F.R / 8)| * Real.log n := by positivity
    nlinarith
  have hO3 := hO.mul
  rw [← h𝒩, ← hνd] at hO3
  have hz : ∀ x, ‖x‖ < F.R / 2 → Φ.us 𝒩 (Real.exp (-p4)) (Real.exp (-(ν * p4))) x + v x = 0 := by
    intro x hx
    rw [hv x hx, add_zero]
    refine us_zero Φ (Real.exp_pos _) fun w hw hxw => ?_
    have h1 : closedBall w (Real.exp (-(ν * p4))) ⊆ Sc F.R := by
      refine sc_ball hR hn8 ?_ hrR
      rcases (hmem w).mp hw with h | h
      · exact Or.inl (HN.s1 w h)
      · exact Or.inr (HN.s2 w h)
    have := (h1 hxw).1; linarith
  have hKK : K = Kb + (K - Kb) := by abel
  refine ⟨mult_out hO3 hz, fun p q => ?_, fun p => ?_⟩
  · rw [hKK]
    simp only [ContinuousLinearMap.add_apply (f := Kb), map_add, LinearMap.add_apply, ContinuousLinearMap.add_apply]
    rw [hKb.symm, mult_sym hO3]
  · rw [hKK]
    simp only [ContinuousLinearMap.add_apply (f := Kb)]
    rw [hKb.real, mult_real hO3, lstar_add]

variable {F : FM} {n l0 : ℕ}

set_option maxHeartbeats 1000000 in
/-- The right inverse from steerlem, in the form used by `decay_core`. -/
theorem right_core {s : ℝ} (hs : 3 / 2 < s) {K Kb : XR F.R →L[ℂ] XR F.R} (hg : ∀ i j : WI n ⊕ JJ n l0, Bg F.R (gij K Kb i j)) {A : Set E3} {E6 : ℝ}
    (S : WithLp 2 (EuclideanSpace ℝ (JJ n l0 × WI n) × WB (n := n) l0 K Kb) →L[ℝ] shell s A) (hS : ∀ y, stT hs A hg (S y) = y) (hSn : ‖S‖ ≤ E6)
    (D : Matrix (JJ n l0) (WI n) ℝ) (H : Matrix (WI n) (JJ n l0) ℝ) :
    ∃ f : shell s A, (Matrix.of fun j c => intD hs A hg f (j, c)) = D ∧
      (∀ H' : Matrix (WI n) (JJ n l0) ℝ, trace ((Matrix.of fun a c => intW hs A hg f (a, c)) * ((1 / 2 : ℝ) • (H' * (BB K Kb)ᵀ + (H' * (BB K Kb)ᵀ)ᵀ))) =
        trace (((1 / 2 : ℝ) • (H * (BB K Kb)ᵀ + (H * (BB K Kb)ᵀ)ᵀ)) * ((1 / 2 : ℝ) • (H' * (BB K Kb)ᵀ + (H' * (BB K Kb)ᵀ)ᵀ)))) ∧
      ‖f‖ ≤ E6 * Real.sqrt (‖D‖ ^ 2 + ‖(1 / 2 : ℝ) • (H * (BB K Kb)ᵀ + (H * (BB K Kb)ᵀ)ᵀ)‖ ^ 2) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : Matrix (WI n) (JJ n l0) ℝ, B = BB K Kb := ⟨_, rfl⟩
  rw [← hB]
  have mem : ∀ H : Matrix (WI n) (JJ n l0) ℝ, (WithLp.toLp 2 fun p : WI n × WI n => ((1 / 2 : ℝ) • (H * Bᵀ + (H * Bᵀ)ᵀ)) p.1 p.2 : EuclideanSpace ℝ (WI n × WI n)) ∈ WB (n := n) l0 K Kb := by
    intro H
    refine ⟨fun a b => ?_, fun u hu w hw => ?_⟩
    · change ((1 / 2 : ℝ) • (H * Bᵀ + (H * Bᵀ)ᵀ)) a b = ((1 / 2 : ℝ) • (H * Bᵀ + (H * Bᵀ)ᵀ)) b a
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]; rw [add_comm]
    · have perp : ∀ u ∈ (ranB (n := n) (l0 := l0) K Kb)ᗮ, ∀ j, ∑ a, u a * B a j = 0 := by
        intro u hu j
        have h1 : (WithLp.toLp 2 (B *ᵥ Pi.single j 1) : EuclideanSpace ℝ (WI n)) ∈ ranB (l0 := l0) K Kb := ⟨WithLp.toLp 2 (Pi.single j 1), by rw [hB]; rfl⟩
        have h2 := hu _ h1
        rw [PiLp.inner_apply] at h2
        rw [← h2]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h3 : (B *ᵥ Pi.single j 1) a = B a j := by simp [Matrix.mulVec_single_one]
        change _ = inner ℝ ((B *ᵥ Pi.single j 1) a) (u a)
        rw [h3]; simp
      have e : ∀ a b, ((1 / 2 : ℝ) • (H * Bᵀ + (H * Bᵀ)ᵀ)) a b = 1 / 2 * (∑ j, H a j * B b j + ∑ j, H b j * B a j) := fun a b => by
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, smul_eq_mul]
      change ∑ a, ∑ b, u a * ((1 / 2 : ℝ) • (H * Bᵀ + (H * Bᵀ)ᵀ)) a b * w b = 0
      simp_rw [e]
      have e1 : ∑ a, ∑ b, u a * (1 / 2 * (∑ j, H a j * B b j + ∑ j, H b j * B a j)) * w b =
          1 / 2 * (∑ j, (∑ a, u a * H a j) * (∑ b, w b * B b j) + ∑ j, (∑ a, u a * B a j) * ∑ b, w b * H b j) := by
        have x1 : ∑ j, (∑ a, u a * H a j) * (∑ b, w b * B b j) = ∑ a, ∑ b, ∑ j, u a * H a j * (w b * B b j) := by
          simp_rw [Finset.sum_mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
        have x2 : ∑ j, (∑ a, u a * B a j) * (∑ b, w b * H b j) = ∑ a, ∑ b, ∑ j, u a * B a j * (w b * H b j) := by
          simp_rw [Finset.sum_mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
        rw [x1, x2, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        first
          | exact Finset.sum_congr rfl fun j _ => by ring
          | (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring)
      rw [e1, Finset.sum_eq_zero fun j _ => by rw [perp w hw j, mul_zero], Finset.sum_eq_zero fun j _ => by rw [perp u hu j, zero_mul]]; ring
  obtain ⟨W, hW⟩ : ∃ W : WB (n := n) l0 K Kb, W = ⟨_, mem H⟩ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : WithLp 2 (EuclideanSpace ℝ (JJ n l0 × WI n) × WB (n := n) l0 K Kb), y = WithLp.toLp 2 (WithLp.toLp 2 fun p => D p.1 p.2, W) := ⟨_, rfl⟩
  have hyT := hS y
  have k1 : (stT hs A hg (S y)).fst = intD hs A hg (S y) := rfl
  have k2 : (stT hs A hg (S y)).snd = ((WB (n := n) l0 K Kb).orthogonalProjection) (intW hs A hg (S y)) := rfl
  rw [hyT] at k1 k2
  refine ⟨S y, ?_, fun H' => ?_, ?_⟩
  · ext j c
    rw [Matrix.of_apply, ← k1, hy] <;> rfl
  · obtain ⟨W', hW'⟩ : ∃ W' : WB (n := n) l0 K Kb, W' = ⟨_, mem H'⟩ := ⟨_, rfl⟩
    have h1 := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := WB (n := n) l0 K Kb) W' (intW hs A hg (S y))
    rw [← k2] at h1
    have hyW : y.snd = W := by rw [hy] <;> rfl
    rw [hyW] at h1
    have sy : ∀ a b, ((1 / 2 : ℝ) • (H' * Bᵀ + (H' * Bᵀ)ᵀ)) a b = ((1 / 2 : ℝ) • (H' * Bᵀ + (H' * Bᵀ)ᵀ)) b a := fun a b => by
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]; rw [add_comm]
    have tr : ∀ X : Matrix (WI n) (WI n) ℝ, trace (X * ((1 / 2 : ℝ) • (H' * Bᵀ + (H' * Bᵀ)ᵀ))) = ∑ a, ∑ b, X a b * ((1 / 2 : ℝ) • (H' * Bᵀ + (H' * Bᵀ)ᵀ)) a b := by
      intro X
      rw [trace]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [diag, Matrix.mul_apply]; exact Finset.sum_congr rfl fun b _ => by rw [sy b a]
    have inn : ∀ u w : EuclideanSpace ℝ (WI n × WI n), inner ℝ u w = ∑ a, ∑ b, u (a, b) * w (a, b) := fun u w => by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp [mul_comm]
    have h2 : inner ℝ (W : EuclideanSpace ℝ (WI n × WI n)) (W' : EuclideanSpace ℝ (WI n × WI n)) = inner ℝ (intW hs A hg (S y)) (W' : EuclideanSpace ℝ (WI n × WI n)) := h1
    rw [inn, inn, hW, hW'] at h2
    first
      | (rw [tr, tr]; exact h2.symm)
      | (simp only [tr]; exact h2.symm)
      | (erw [tr, tr]; exact h2.symm)
  · have h1 := S.le_of_opNorm_le hSn y
    have h2 : ‖y‖ = Real.sqrt (‖D‖ ^ 2 + ‖(1 / 2 : ℝ) • (H * Bᵀ + (H * Bᵀ)ᵀ)‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg y)]
      congr 1
      rw [WithLp.prod_norm_sq_eq_of_L2, hy]
      have a1 : ‖(WithLp.toLp 2 fun p : JJ n l0 × WI n => D p.1 p.2 : EuclideanSpace ℝ (JJ n l0 × WI n))‖ = ‖D‖ := pn _
      have a2 : ‖W‖ = ‖(1 / 2 : ℝ) • (H * Bᵀ + (H * Bᵀ)ᵀ)‖ := by
        have : ‖W‖ = ‖(W : EuclideanSpace ℝ (WI n × WI n))‖ := rfl
        rw [this, hW]; exact pn _
      change ‖(WithLp.toLp 2 fun p : JJ n l0 × WI n => D p.1 p.2 : EuclideanSpace ℝ (JJ n l0 × WI n))‖ ^ 2 + ‖W‖ ^ 2 = _
      rw [a1, a2]
    rwa [h2] at h1

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.FM.outer_facts
#print axioms PaperVerify.IM8.FM.right_core
