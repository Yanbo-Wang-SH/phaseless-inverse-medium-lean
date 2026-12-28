import PaperVerify.IM8DcCore2
import PaperVerify.IM8DcSv

/-!
# lem:decay: the jet of `Re(𝒮C𝒮ᵗ)` and complex matrix algebra

* `tr0, tr1, tr2`: the three jet coefficients of `s c sᵗ`; `trip_jet`; `tr_bd`, `tr_pert` (entrywise bounds);
* `re_p1`, `re_p2`: for `s = 𝒮Z` the real parts are `p1, p2` of `IM8DcCore2`;
* `Lb_low`: `‖X‖ ≤ (9/4)‖LXLᵗ‖`.
-/

open MeasureTheory Metric Set Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

namespace PaperVerify.IM8

section mat
variable {d : Type*} [Fintype d]

def reM {p q : Type*} (M : Matrix p q ℂ) : Matrix p q ℝ := M.map Complex.re
def imM {p q : Type*} (M : Matrix p q ℂ) : Matrix p q ℝ := M.map Complex.im

theorem reM_mul {p q r : Type*} [Fintype q] (M : Matrix p q ℂ) (N : Matrix q r ℂ) : reM (M * N) = reM M * reM N - imM M * imM N := by
  ext i j
  simp only [reM, imM, Matrix.map_apply, Matrix.mul_apply, Matrix.sub_apply, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
theorem imM_mul {p q r : Type*} [Fintype q] (M : Matrix p q ℂ) (N : Matrix q r ℂ) : imM (M * N) = reM M * imM N + imM M * reM N := by
  ext i j
  simp only [reM, imM, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]
theorem reM_add {p q : Type*} (M N : Matrix p q ℂ) : reM (M + N) = reM M + reM N := by ext i j; simp [reM]
theorem reM_ofReal {p q : Type*} (M : Matrix p q ℝ) : reM (M.map Complex.ofReal) = M := by ext i j; simp [reM]
theorem imM_ofReal {p q : Type*} (M : Matrix p q ℝ) : imM (M.map Complex.ofReal) = 0 := by ext i j; simp [imM]
theorem reM_t {p q : Type*} (M : Matrix p q ℂ) : reM Mᵀ = (reM M)ᵀ := rfl
theorem imM_t {p q : Type*} (M : Matrix p q ℂ) : imM Mᵀ = (imM M)ᵀ := rfl

/-- Jet coefficients. -/
def tr0 (s0 c0 : Matrix d d ℂ) : Matrix d d ℂ := s0 * c0 * s0ᵀ
def tr1 (s0 s1 c0 c1 : Matrix d d ℂ) : Matrix d d ℂ := s1 * c0 * s0ᵀ + s0 * c1 * s0ᵀ + s0 * c0 * s1ᵀ
def tr2 (s0 s1 s2 c0 c1 c2 : Matrix d d ℂ) : Matrix d d ℂ :=
  s2 * c0 * s0ᵀ + s0 * c2 * s0ᵀ + s0 * c0 * s2ᵀ + s1 * c1 * s0ᵀ + s0 * c1 * s1ᵀ + s1 * c0 * s1ᵀ

theorem tri_apply {R : Type*} [CommRing R] (M N K : Matrix d d R) (a b : d) : (M * N * Kᵀ) a b = ∑ x, ∑ y, M a x * N x y * K b y := by
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]; rfl

theorem Jt2.mulC {g h : ℝ → ℂ} {a b c a' b' c' : ℂ} (hg : Jt2 g a b c) (hh : Jt2 h a' b' c') :
    Jt2 (fun τ => g τ * h τ) (a * a') (a * b' + b * a') (a * c' + b * b' + c * a') := by
  have := Jt2.bil (ContinuousLinearMap.mul ℝ ℂ) hg hh
  simpa using this

theorem trip_jet {s c : ℝ → Matrix d d ℂ} {s0 s1 s2 c0 c1 c2 : Matrix d d ℂ} (hs : ∀ a b, Jt2 (fun τ => s τ a b) (s0 a b) (s1 a b) (s2 a b))
    (hc : ∀ a b, Jt2 (fun τ => c τ a b) (c0 a b) (c1 a b) (c2 a b)) (a b : d) :
    Jt2 (fun τ => (s τ * c τ * (s τ)ᵀ) a b) (tr0 s0 c0 a b) (tr1 s0 s1 c0 c1 a b) (tr2 s0 s1 s2 c0 c1 c2 a b) := by
  have h := Jt2.sum Finset.univ fun x => Jt2.sum Finset.univ fun y => ((hs a x).mulC (hc x y)).mulC (hs b y)
  have e0 : tr0 s0 c0 a b = ∑ x, ∑ y, s0 a x * c0 x y * s0 b y := tri_apply _ _ _ _ _
  have e1 : tr1 s0 s1 c0 c1 a b = ∑ x, ∑ y, (s0 a x * c0 x y * s1 b y + (s0 a x * c1 x y + s1 a x * c0 x y) * s0 b y) := by
    simp only [tr1, Matrix.add_apply, tri_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have e2 : tr2 s0 s1 s2 c0 c1 c2 a b = ∑ x, ∑ y, (s0 a x * c0 x y * s2 b y + (s0 a x * c1 x y + s1 a x * c0 x y) * s1 b y +
      (s0 a x * c2 x y + s1 a x * c1 x y + s2 a x * c0 x y) * s0 b y) := by
    simp only [tr2, Matrix.add_apply, tri_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e0, e1, e2]
  refine Jt2.congr h fun τ => ?_
  exact tri_apply _ _ _ _ _

/-- Entrywise bounds. -/
theorem tri_bd {M N K : Matrix d d ℂ} {A B C : ℝ} (hA : ∀ a b, ‖M a b‖ ≤ A) (hB : ∀ a b, ‖N a b‖ ≤ B) (hC : ∀ a b, ‖K a b‖ ≤ C) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (a b : d) :
    ‖(M * N * Kᵀ) a b‖ ≤ (Fintype.card d : ℝ) ^ 2 * (A * B * C) := by
  rw [tri_apply]
  calc ‖∑ x, ∑ y, M a x * N x y * K b y‖ ≤ ∑ _x : d, ∑ _y : d, A * B * C := by
        refine norm_sum_le_of_le _ fun x _ => norm_sum_le_of_le _ fun y _ => ?_
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (hA a x) (hB x y) (norm_nonneg _) hA0) (hC b y) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem tr_map (L : Matrix d d ℂ) (s0 s1 s2 c0 c1 c2 : Matrix d d ℂ) : tr0 (L * s0) c0 = L * tr0 s0 c0 * Lᵀ ∧ tr1 (L * s0) (L * s1) c0 c1 = L * tr1 s0 s1 c0 c1 * Lᵀ ∧
    tr2 (L * s0) (L * s1) (L * s2) c0 c1 c2 = L * tr2 s0 s1 s2 c0 c1 c2 * Lᵀ := by
  simp only [tr0, tr1, tr2, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, and_self]

theorem tr_map' (Z : Matrix d d ℂ) (s0 s1 s2 c0 c1 c2 : Matrix d d ℂ) : tr0 (s0 * Z) c0 = tr0 s0 (Z * c0 * Zᵀ) ∧ tr1 (s0 * Z) (s1 * Z) c0 c1 = tr1 s0 s1 (Z * c0 * Zᵀ) (Z * c1 * Zᵀ) ∧
    tr2 (s0 * Z) (s1 * Z) (s2 * Z) c0 c1 c2 = tr2 s0 s1 s2 (Z * c0 * Zᵀ) (Z * c1 * Zᵀ) (Z * c2 * Zᵀ) := by
  simp only [tr0, tr1, tr2, Matrix.transpose_mul, Matrix.mul_assoc, and_self]

/-- `s_i = l_i + t_i` with `t_i` small: bound for the difference. -/
theorem tr_pert {l0 l1 l2 t0 t1 t2 c0 c1 c2 : Matrix d d ℂ} {N ε G ρ : ℝ} (hN : 0 ≤ N) (hε : 0 ≤ ε) (hεN : ε ≤ N) (hG : 0 ≤ G) (hρ : 0 ≤ ρ)
    (a0 : ∀ a b, ‖l0 a b‖ ≤ N) (a1 : ∀ a b, ‖l1 a b‖ ≤ N * ρ) (a2 : ∀ a b, ‖l2 a b‖ ≤ N * ρ ^ 2)
    (b0 : ∀ a b, ‖t0 a b‖ ≤ ε) (b1 : ∀ a b, ‖t1 a b‖ ≤ ε * ρ) (b2 : ∀ a b, ‖t2 a b‖ ≤ ε * ρ ^ 2)
    (g0 : ∀ a b, ‖c0 a b‖ ≤ G) (g1 : ∀ a b, ‖c1 a b‖ ≤ G * ρ) (g2 : ∀ a b, ‖c2 a b‖ ≤ G * ρ ^ 2) (a b : d) :
    ‖(tr1 (l0 + t0) (l1 + t1) c0 c1 - tr1 l0 l1 c0 c1) a b‖ ≤ 9 * (Fintype.card d : ℝ) ^ 2 * (ε * G * N) * ρ ∧
    ‖(tr2 (l0 + t0) (l1 + t1) (l2 + t2) c0 c1 c2 - tr2 l0 l1 l2 c0 c1 c2) a b‖ ≤ 18 * (Fintype.card d : ℝ) ^ 2 * (ε * G * N) * ρ ^ 2 := by
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = (Fintype.card d : ℝ) ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D2 := by rw [hD2]; positivity
  -- one term: `(l+t)c(l'+t')ᵗ - lcl'ᵗ`
  have one : ∀ {l t c l' t' : Matrix d d ℂ} {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → (∀ a b, ‖l a b‖ ≤ N * x) → (∀ a b, ‖t a b‖ ≤ ε * x) → (∀ a b, ‖c a b‖ ≤ G * y) →
      (∀ a b, ‖l' a b‖ ≤ N * z) → (∀ a b, ‖t' a b‖ ≤ ε * z) → ∀ a b, ‖((l + t) * c * (l' + t')ᵀ - l * c * l'ᵀ) a b‖ ≤ 3 * D2 * (ε * G * N) * (x * y * z) := by
    intro l t c l' t' x y z hx hy hz h1 h2 h3 h4 h5 a b
    have e : (l + t) * c * (l' + t')ᵀ - l * c * l'ᵀ = l * c * t'ᵀ + t * c * l'ᵀ + t * c * t'ᵀ := by
      rw [Matrix.transpose_add]; simp only [Matrix.add_mul, Matrix.mul_add]; abel
    rw [e, Matrix.add_apply, Matrix.add_apply]
    have k1 := tri_bd h1 h3 h5 (by positivity) (by positivity) a b
    have k2 := tri_bd h2 h3 h4 (by positivity) (by positivity) a b
    have k3 := tri_bd h2 h3 h5 (by positivity) (by positivity) a b
    rw [← hD2] at k1 k2 k3
    have k4 : D2 * (ε * x * (G * y) * (ε * z)) ≤ D2 * (ε * x * (G * y) * (N * z)) := by gcongr
    have m1 := norm_add_le ((l * c * t'ᵀ) a b + (t * c * l'ᵀ) a b) ((t * c * t'ᵀ) a b)
    have m2 := norm_add_le ((l * c * t'ᵀ) a b) ((t * c * l'ᵀ) a b)
    linarith
  have a0' : ∀ a b, ‖l0 a b‖ ≤ N * 1 := fun a b => by rw [mul_one]; exact a0 a b
  have b0' : ∀ a b, ‖t0 a b‖ ≤ ε * 1 := fun a b => by rw [mul_one]; exact b0 a b
  have g0' : ∀ a b, ‖c0 a b‖ ≤ G * 1 := fun a b => by rw [mul_one]; exact g0 a b
  have hρ2 : 0 ≤ ρ ^ 2 := by positivity
  rw [← hD2]
  constructor
  · have q1 := one hρ zero_le_one zero_le_one a1 b1 g0' a0' b0' a b
    have q2 := one zero_le_one hρ zero_le_one a0' b0' g1 a0' b0' a b
    have q3 := one zero_le_one zero_le_one hρ a0' b0' g0' a1 b1 a b
    have e : tr1 (l0 + t0) (l1 + t1) c0 c1 - tr1 l0 l1 c0 c1 = ((l1 + t1) * c0 * (l0 + t0)ᵀ - l1 * c0 * l0ᵀ) + ((l0 + t0) * c1 * (l0 + t0)ᵀ - l0 * c1 * l0ᵀ) +
        ((l0 + t0) * c0 * (l1 + t1)ᵀ - l0 * c0 * l1ᵀ) := by simp only [tr1]; abel
    rw [e, Matrix.add_apply, Matrix.add_apply]
    refine (norm_add₃_le).trans ?_
    linarith
  · have q1 := one hρ2 zero_le_one zero_le_one a2 b2 g0' a0' b0' a b
    have q2 := one zero_le_one hρ2 zero_le_one a0' b0' g2 a0' b0' a b
    have q3 := one zero_le_one zero_le_one hρ2 a0' b0' g0' a2 b2 a b
    have q4 := one hρ hρ zero_le_one a1 b1 g1 a0' b0' a b
    have q5 := one zero_le_one hρ hρ a0' b0' g1 a1 b1 a b
    have q6 := one hρ zero_le_one hρ a1 b1 g0' a1 b1 a b
    have e : tr2 (l0 + t0) (l1 + t1) (l2 + t2) c0 c1 c2 - tr2 l0 l1 l2 c0 c1 c2 =
        (((l2 + t2) * c0 * (l0 + t0)ᵀ - l2 * c0 * l0ᵀ) + ((l0 + t0) * c2 * (l0 + t0)ᵀ - l0 * c2 * l0ᵀ) + ((l0 + t0) * c0 * (l2 + t2)ᵀ - l0 * c0 * l2ᵀ)) +
        (((l1 + t1) * c1 * (l0 + t0)ᵀ - l1 * c1 * l0ᵀ) + ((l0 + t0) * c1 * (l1 + t1)ᵀ - l0 * c1 * l1ᵀ) + ((l1 + t1) * c0 * (l1 + t1)ᵀ - l1 * c0 * l1ᵀ)) := by
      simp only [tr2]; abel
    rw [e, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le norm_add₃_le).trans ?_)
    linarith

/-- The real parts are `p1, p2`. -/
theorem re_p (S : Matrix d d ℝ) (s1 s2 c0 c1 c2 : Matrix d d ℂ) :
    reM (tr0 (S.map Complex.ofReal) c0) = S * reM c0 * Sᵀ ∧
    reM (tr1 (S.map Complex.ofReal) s1 c0 c1) = p1 S (reM c0) (imM c0) (reM s1) (imM s1) (reM c1) ∧
    reM (tr2 (S.map Complex.ofReal) s1 s2 c0 c1 c2) = p2 S (reM c0) (imM c0) (reM s1) (imM s1) (reM c1) (imM c1) (reM s2) (imM s2) (reM c2) := by
  have hS : reM (S.map Complex.ofReal) = S := reM_ofReal S
  have hS' : imM (S.map Complex.ofReal) = 0 := imM_ofReal S
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [tr0, tr1, tr2, p1, p2, reM_add, reM_mul, imM_mul, reM_t, imM_t, hS, hS', transpose_zero, Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero, zero_add,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    try abel

/-- The Frobenius norm is determined by symmetric tests. -/
theorem fro_of_test {M : Matrix d d ℝ} (hM : ∀ a b, M a b = M b a) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y : EuclideanSpace ℝ (d × d), (∀ a b, y (a, b) = y (b, a)) → |∑ a, ∑ b, y (a, b) * M a b| ≤ K * ‖y‖) : ‖M‖ ≤ K := by
  obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ (d × d), ∀ a b, y (a, b) = M a b := ⟨WithLp.toLp 2 fun p => M p.1 p.2, fun a b => rfl⟩
  have h1 := h y fun a b => by rw [hy, hy, hM]
  have h2 : ‖y‖ = ‖M‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [fsn, fs, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hy, Real.norm_eq_abs, sq_abs]
  have h3 : ∑ a, ∑ b, y (a, b) * M a b = ‖M‖ ^ 2 := by
    rw [fsn, fs]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hy, pow_two]
  rw [h2, h3, abs_of_nonneg (by positivity)] at h1
  rcases (norm_nonneg M).eq_or_lt with h0 | h0
  · rw [← h0]; exact hK
  · exact le_of_mul_le_mul_right (by rw [← pow_two]; exact h1) h0

theorem low_two {L X : Matrix d d ℝ} (hL : ∀ x : d → ℝ, 2 / 3 * nm x ≤ nm (L *ᵥ x)) : ‖X‖ ≤ 9 / 4 * ‖L * X * Lᵀ‖ := by
  have one : ∀ X : Matrix d d ℝ, ‖X‖ ≤ 3 / 2 * ‖L * X‖ := by
    intro X
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, fsn, fsn, fs, fs, Finset.sum_comm, Finset.sum_comm (f := fun i j => (L * X) i j ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := hL fun i => X i j
    have h2 : nm (fun i => X i j) ^ 2 = ∑ i, X i j ^ 2 := by rw [nm_sq]; exact Finset.sum_congr rfl fun i _ => by rw [pow_two]
    have h3 : nm (L *ᵥ fun i => X i j) ^ 2 = ∑ i, (L * X) i j ^ 2 := by rw [nm_sq]; exact Finset.sum_congr rfl fun i _ => by rw [pow_two]; rfl
    rw [← h2, ← h3]
    have h4 := nm_nonneg (fun i => X i j)
    have h5 : (2 / 3 * nm fun i => X i j) ^ 2 ≤ nm (L *ᵥ fun i => X i j) ^ 2 := by gcongr
    nlinarith
  have h1 := one X
  have h2 := one (L * X)ᵀ
  have h3 : ‖(L * X)ᵀ‖ = ‖L * X‖ := nT _
  have h4 : L * (L * X)ᵀ = (L * X * Lᵀ)ᵀ := by rw [Matrix.transpose_mul (L * X), Matrix.transpose_transpose]
  rw [h3, h4, nT] at h2
  linarith

end mat

namespace FM
variable {F : FM} {n : ℕ} {Kb : XR F.R →L[ℂ] XR F.R}

/-- Bessel. -/
theorem hb_bessel (g : XR F.R) : ∑ a : WI n, ‖pair (muR F.R) (F.hb' n a) g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  have h := (F.hb_on n).sum_inner_products_le (x := g) (s := Finset.univ)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) h
  congr 2
  rw [pair_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [star_ae (F.hb' n a)] with x h
  rw [hb_star] at h
  rw [RCLike.inner_apply, mul_comm]
  congr 1

theorem Lb_low (hKb : KB F Kb) (x : WI n → ℝ) : 2 / 3 * nm x ≤ nm (F.Lb n Kb *ᵥ x) := by
  have h2 := (KbV_half hKb).trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)
  obtain ⟨X, hX⟩ : ∃ X : XR F.R, X = ∑ c, (x c : ℂ) • F.hb' n c := ⟨_, rfl⟩
  have hXn : ‖X‖ = nm x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (nm_nonneg _)).mp ?_
    have h1 := (F.hb_on n).inner_sum (fun c => (x c : ℂ)) (fun c => (x c : ℂ)) Finset.univ
    rw [← hX, inner_self_eq_norm_sq_to_K] at h1
    have h3 : ∑ c, (starRingEnd ℂ) (x c : ℂ) * (x c : ℂ) = ((nm x ^ 2 : ℝ) : ℂ) := by
      rw [nm_sq, dotProduct]; push_cast; exact Finset.sum_congr rfl fun c _ => by rw [Complex.conj_ofReal]
    rw [h3] at h1; exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h1)
  -- `w_a = (KbV q_a, X)`, `(Lx)_a - x_a = (h^b_a, w)`, `w = (I-VK_b)^{-1}X - X`
  have hVK : ‖(Vre F.k F.R).comp Kb‖ ≤ 1 / 4 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right F.V_le_CG (norm_nonneg _)).trans hKb.small)
  have hVK2 := hVK.trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)
  obtain ⟨r, hr⟩ : ∃ r, r = ivO ((Vre F.k F.R).comp Kb) X := ⟨_, rfl⟩
  have hr1 : r = X + ((Vre F.k F.R).comp Kb) r := by have := (ivO_spec hVK2).1 X; rw [← hr, sub_eq_iff_eq_add] at this; exact this
  have hrn : ‖r - X‖ ≤ 1 / 3 * ‖X‖ := by
    have a1 : r - X = ((Vre F.k F.R).comp Kb) r := by rw [sub_eq_iff_eq_add']; exact hr1
    have a2 : ‖r - X‖ ≤ 1 / 4 * ‖r‖ := by rw [a1]; exact ((Vre F.k F.R).comp Kb).le_of_opNorm_le hVK r
    have a3 : ‖r‖ ≤ ‖X‖ + ‖r - X‖ := by have := norm_add_le X (r - X); rwa [add_sub_cancel] at this
    linarith
  have hq : ∀ a, pair (muR F.R) (F.qa n Kb a) X = pair (muR F.R) (F.hb' n a) r := by
    intro a
    have a1 : F.hb' n a = F.qa n Kb a - Kb (Vre F.k F.R (F.qa n Kb a)) := ((ivO_spec h2).1 (F.hb' n a)).symm
    conv_rhs => rw [a1]
    rw [map_sub, ContinuousLinearMap.sub_apply, hKb.symm, Vre_symm, ← map_sub]
    congr 1
    exact ((ivO_spec hVK2).1 X).symm.trans (by rw [← hr]; rfl)
  have hLx : ∀ a, ((F.Lb n Kb *ᵥ x) a : ℂ) - (x a : ℂ) = pair (muR F.R) (F.hb' n a) (r - X) := by
    intro a
    rw [map_sub, ← hq]
    congr 1
    · rw [Matrix.mulVec, dotProduct, hX, map_sum]; push_cast
      exact Finset.sum_congr rfl fun c _ => by rw [Lb_eq hKb, map_smul, smul_eq_mul, pair_symm]; ring
    · rw [hX, map_sum]
      simp_rw [map_smul, hb_pair, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp
  have hdiff : nm (F.Lb n Kb *ᵥ x - x) ≤ 1 / 3 * nm x := by
    refine le_of_sq_le_sq ?_ (by have := nm_nonneg x; positivity)
    have h3 := hb_bessel (n := n) (r - X)
    have h4 : nm (F.Lb n Kb *ᵥ x - x) ^ 2 = ∑ a : WI n, ‖pair (muR F.R) (F.hb' n a) (r - X)‖ ^ 2 := by
      rw [nm_sq, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hLx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, Pi.sub_apply, pow_two]
    rw [h4]
    refine h3.trans ?_
    rw [← hXn]; gcongr
  have h5 : nm x ≤ nm (F.Lb n Kb *ᵥ x) + nm (F.Lb n Kb *ᵥ x - x) := by
    have := nm_sub (F.Lb n Kb *ᵥ x) (F.Lb n Kb *ᵥ x - x)
    rwa [sub_sub_cancel] at this
  linarith

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.trip_jet
#print axioms PaperVerify.IM8.tr_pert
#print axioms PaperVerify.IM8.re_p
#print axioms PaperVerify.IM8.FM.Lb_low
