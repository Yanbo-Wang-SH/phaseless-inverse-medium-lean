import PaperVerify.IM8SphArea
import PaperVerify.IM8WaveSphere

/-!
# Bound for regular waves without a hypothesis on `sup|Y_{lm}|`

The `S_Y` in `IM8WaveSphere.wave_sphere_bound` is replaced by the value `√(n/(4π))` from the addition theorem:
* `angPt`: the point of the unit sphere with real angles `(x,y)`; `ang_real`: `ang u v w 1 (x,y)` is its
  complexification; `angPt_norm`: `u, v, w` orthonormal ⇒ `‖angPt‖ = 1`;
* `eval_map_real`: the value of a complexified real polynomial at a real point equals its real value;
* **`wave_Y_bound`**: `Y₀…Y_{n−1}` an orthonormal basis of `Hl l`, `Yᵢ = P|_{S²}`, `P` a real homogeneous polynomial
  of degree `l` ⇒ the extension of the regular wave `j_l(k|x|)Yᵢ(x̂)` at the complex angular coordinates of radius `r`
  is `≤ |j_l(kr)| · √(n/(4π)) · e^{l(|Im α|+|Im β|)}`.
  With `n = 2l+1` this is the bound of the paper in steerlem, Step 3, with real supremum at most `√((2l+1)/(4π))`.
-/

open Complex MvPolynomial
open scoped Real

namespace PaperVerify.IM8

noncomputable def angPt (u v w : Fin 3 → ℝ) (x y : ℝ) : E3 :=
  WithLp.toLp 2 (fun i => Real.cos y * (Real.cos x * u i + Real.sin x * v i) + Real.sin y * w i)

theorem ang_real (u v w : Fin 3 → ℝ) (x y : ℝ) :
    ang u v w 1 ((x : ℂ), (y : ℂ)) = fun i => ((angPt u v w x y i : ℝ) : ℂ) := by
  funext i; simp [ang, angPt]

theorem angPt_norm (u v w : Fin 3 → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (x y : ℝ) : angPt u v w x y ∈ Metric.sphere (0 : E3) 1 := by
  have h := ang_dot u v w 1 hu hv hw huv huw hvw ((x : ℂ), (y : ℂ))
  rw [ang_real] at h
  have h2 : ((∑ i, angPt u v w x y i * angPt u v w x y i : ℝ) : ℂ) = 1 := by
    push_cast; simpa using h
  have h' : ∑ i, angPt u v w x y i * angPt u v w x y i = 1 := by exact_mod_cast h2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [show ∑ i, angPt u v w x y i ^ 2 = 1 by simpa [sq] using h', Real.sqrt_one]

theorem eval_map_real (P : MvPolynomial (Fin 3) ℝ) (g : Fin 3 → ℝ) :
    eval (fun i => (g i : ℂ)) (map Complex.ofRealHom P) = ((eval g P : ℝ) : ℂ) := by
  rw [eval_map]
  exact (eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) g P).symm

/-- **Bound for regular waves at complex angular coordinates (with the addition theorem inserted)**. -/
theorem wave_Y_bound (u v w : Fin 3 → ℝ)
    (hu : ∑ i, u i * u i = 1) (hv : ∑ i, v i * v i = 1) (hw : ∑ i, w i * w i = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0) (hvw : ∑ i, v i * w i = 0)
    (l : ℕ) {n : ℕ} (Y : Fin n → S2 → ℝ) (hON : ON sigma2 Y)
    (hspan : Submodule.span ℝ (Set.range Y) = Hl l) (j : Fin n)
    (P : MvPolynomial (Fin 3) ℝ) (hP : P.IsHomogeneous l) (hPY : polyFun P = Y j)
    (k r : ℝ) (p : ℂ × ℂ) :
    ‖gRad l k (∑ i, ang u v w r p i * ang u v w r p i) *
        eval (ang u v w r p) (map Complex.ofRealHom P)‖ ≤
      ‖sbjC l ((k : ℂ) * r)‖ * (Real.sqrt (n / (4 * π)) * Real.exp (l * (|p.1.im| + |p.2.im|))) := by
  have hPC := hP.map Complex.ofRealHom
  refine wave_sphere_bound u v w hu hv hw huv huw hvw l k r _ hPC hPC.totalDegree_le
    (fun x y => ?_) p
  rw [ang_real, eval_map_real, Complex.norm_real, Real.norm_eq_abs]
  have hmem := angPt_norm u v w hu hv hw huv huw hvw x y
  have hval : eval (fun i => angPt u v w x y i) P = Y j ⟨angPt u v w x y, hmem⟩ := by
    rw [← hPY]; rfl
  rw [hval]
  exact (spherical_addition_4pi l Y hON hspan _).2 j

end PaperVerify.IM8

#print axioms PaperVerify.IM8.angPt_norm
#print axioms PaperVerify.IM8.wave_Y_bound
