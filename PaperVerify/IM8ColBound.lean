import PaperVerify.IM8SphDim
import PaperVerify.IM8WaveY
import PaperVerify.IM8SbjComplex

/-!
# steerlem, step 3: bounds for the columns at complex points (complex radius)

A complex point is written `z = ρ·φ(α,β)`, where `ρ ∈ ℂ` is the complex radius (`r_z = (z·z)^{1/2}` in the paper)
and `φ = ang u v w 1` are the angular coordinates on the complex unit sphere.
* `dot_smul_ang`: `z·z = ρ²`;
* **`wave_complex`**: `g_l(z·z)P(z) = j_l(kρ) P(φ(α,β))` (`P` homogeneous of degree `l`);
* **`col_bound`**: `Yᵢ = P|_{S²}` a member of an orthonormal basis of `Hl l`, `0 < kR ≤ 1/2`, `|kρ| ≤ 1` ⇒
  `|g_l(z·z)P(z)|²/a_l(R)² ≤ (64/9)(2l+3)(|ρ|/R)^{2l}R^{−3} · ((l+1)³/(4π)) · e^{2l(|Im α|+|Im β|)}`.
  This combines the bound `|j_l(kr_z)|/a_l(R) ≤ C√(2l+3)(|r_z|/R)^l` of the paper with its angular bound, a
  polynomial times `e^{Cld′}`, without unproved hypotheses (spherical harmonics are defined through `Hl l`; the
  polynomial in the bound is `(l+1)³`).
-/

open Complex MvPolynomial
open scoped Real Nat

namespace PaperVerify.IM8

theorem dot_smul_ang (u v w : Fin 3 → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (ρ : ℂ) (p : ℂ × ℂ) :
    ∑ i, (ρ • ang u v w 1 p) i * (ρ • ang u v w 1 p) i = ρ ^ 2 := by
  have h := ang_dot u v w 1 hu hv hw huv huw hvw p
  simp only [Pi.smul_apply, smul_eq_mul]
  calc ∑ i, ρ * ang u v w 1 p i * (ρ * ang u v w 1 p i)
      = ρ ^ 2 * ∑ i, ang u v w 1 p i * ang u v w 1 p i := by
        rw [Finset.mul_sum]; congr 1; funext i; ring
    _ = ρ ^ 2 := by rw [h]; push_cast; ring

theorem wave_complex (u v w : Fin 3 → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (l : ℕ) (k : ℝ) (PC : MvPolynomial (Fin 3) ℂ) (hP : PC.IsHomogeneous l) (ρ : ℂ) (p : ℂ × ℂ) :
    gRad l k (∑ i, (ρ • ang u v w 1 p) i * (ρ • ang u v w 1 p) i) * eval (ρ • ang u v w 1 p) PC =
      sbjC l ((k : ℂ) * ρ) * eval (ang u v w 1 p) PC := by
  rw [dot_smul_ang u v w hu hv hw huv huw hvw, hP.eval_smul, sbjC_factor]; ring

/-- **Bound for the columns at complex points**. -/
theorem col_bound (u v w : Fin 3 → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (l : ℕ) {n : ℕ} (Y : Fin n → S2 → ℝ) (hON : ON sigma2 Y)
    (hspan : Submodule.span ℝ (Set.range Y) = Hl l) (j : Fin n)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.IsHomogeneous l) (hPY : polyFun P = Y j)
    {k R : ℝ} (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1 / 2) {ρ : ℂ} (hρ : ‖(k : ℂ) * ρ‖ ≤ 1)
    (p : ℂ × ℂ) :
    ‖gRad l k (∑ i, (ρ • ang u v w 1 p) i * (ρ • ang u v w 1 p) i) *
        eval (ρ • ang u v w 1 p) (map Complex.ofRealHom P)‖ ^ 2 / alSq l k R ≤
      64 / 9 * (2 * l + 3) * (‖ρ‖ / R) ^ (2 * l) / R ^ 3 *
        ((((l : ℝ) + 1) ^ 3 / (4 * π)) * Real.exp (2 * l * (|p.1.im| + |p.2.im|))) := by
  have hPC := hP.map Complex.ofRealHom
  rw [wave_complex u v w hu hv hw huv huw hvw l k _ hPC ρ p]
  set S := Real.sqrt (((l : ℝ) + 1) ^ 3 / (4 * π))
  -- angular bound
  have hY : ∀ x y : ℝ, ‖eval (ang u v w 1 ((x : ℂ), (y : ℂ))) (map Complex.ofRealHom P)‖ ≤ S := by
    intro x y
    rw [ang_real, eval_map_real, Complex.norm_real, Real.norm_eq_abs]
    have hmem := angPt_norm u v w hu hv hw huv huw hvw x y
    have hval : eval (fun i => angPt u v w x y i) P = Y j ⟨angPt u v w x y, hmem⟩ := by
      rw [← hPY]; rfl
    rw [hval]
    exact Y_sup_bound l Y hON hspan j _
  have hang := ang_poly_bound u v w 1 _ hPC.totalDegree_le hY p
  set T := S * Real.exp (l * |p.1.im|) * Real.exp (l * |p.2.im|)
  have hT0 : 0 ≤ T := by positivity
  have hW : ‖sbjC l ((k : ℂ) * ρ) * eval (ang u v w 1 p) (map Complex.ofRealHom P)‖ ≤
      ‖sbjC l ((k : ℂ) * ρ)‖ * T := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hang (norm_nonneg _)
  have hA : 0 < alSq l k R := by
    obtain ⟨h1, -⟩ := al_bounds l hk hR hkR
    refine lt_of_lt_of_le ?_ h1
    have hd : (0 : ℝ) < ((2 * l + 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
    positivity
  have hrat := regular_ratio l hk hR hkR hρ
  have hT2 : T ^ 2 = ((l : ℝ) + 1) ^ 3 / (4 * π) * Real.exp (2 * l * (|p.1.im| + |p.2.im|)) := by
    simp only [T, S, mul_pow]
    rw [Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc,
      ← Real.exp_add]
    congr 2; push_cast; ring
  rw [← hT2]
  calc ‖sbjC l ((k : ℂ) * ρ) * eval (ang u v w 1 p) (map Complex.ofRealHom P)‖ ^ 2 / alSq l k R
      ≤ (‖sbjC l ((k : ℂ) * ρ)‖ * T) ^ 2 / alSq l k R := by
        apply div_le_div_of_nonneg_right _ hA.le
        exact pow_le_pow_left₀ (norm_nonneg _) hW 2
    _ = ‖sbjC l ((k : ℂ) * ρ)‖ ^ 2 / alSq l k R * T ^ 2 := by ring
    _ ≤ 64 / 9 * (2 * l + 3) * (‖ρ‖ / R) ^ (2 * l) / R ^ 3 * T ^ 2 :=
        mul_le_mul_of_nonneg_right hrat (sq_nonneg _)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.wave_complex
#print axioms PaperVerify.IM8.col_bound
