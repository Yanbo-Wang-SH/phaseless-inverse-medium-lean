import PaperVerify.IM8DcP

/-!
# lem:decay (move): `‖P^{(j)}(0)‖ ≤ E₈β^{-1}‖f‖^j` (concrete finite model)
-/

open MeasureTheory Metric Set Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

namespace PaperVerify.IM8

/-- Removing `L` and the tail. -/
theorem strip_L {d : Type*} [Fintype d] {L : Matrix d d ℝ} (hL : ∀ x : d → ℝ, 2 / 3 * nm x ≤ nm (L *ᵥ x)) {s0 s1 s2 u0 u1 u2 t0 t1 t2 c0 c1 c2 : Matrix d d ℂ}
    (e0 : u0 = L.map Complex.ofReal * s0 + t0) (e1 : u1 = L.map Complex.ofReal * s1 + t1) (e2 : u2 = L.map Complex.ofReal * s2 + t2)
    {m N ε G ρ P : ℝ} (hm : (Fintype.card d : ℝ) ≤ m) (hN : 0 ≤ N) (hε : 0 ≤ ε) (hεN : ε ≤ N) (hG : 0 ≤ G) (hρ : 0 ≤ ρ)
    (a0 : ∀ a b, ‖u0 a b‖ ≤ N) (a1 : ∀ a b, ‖u1 a b‖ ≤ N * ρ) (a2 : ∀ a b, ‖u2 a b‖ ≤ N * ρ ^ 2)
    (b0 : ∀ a b, ‖t0 a b‖ ≤ ε) (b1 : ∀ a b, ‖t1 a b‖ ≤ ε * ρ) (b2 : ∀ a b, ‖t2 a b‖ ≤ ε * ρ ^ 2)
    (g0 : ∀ a b, ‖c0 a b‖ ≤ G) (g1 : ∀ a b, ‖c1 a b‖ ≤ G * ρ) (g2 : ∀ a b, ‖c2 a b‖ ≤ G * ρ ^ 2)
    (h1 : ‖reM (tr1 u0 u1 c0 c1)‖ ≤ P * ρ) (h2 : ‖reM (tr2 u0 u1 u2 c0 c1 c2)‖ ≤ P * ρ ^ 2) :
    ‖reM (tr1 s0 s1 c0 c1)‖ ≤ 9 / 4 * (P + 36 * m ^ 3 * (ε * G * N)) * ρ ∧ ‖reM (tr2 s0 s1 s2 c0 c1 c2)‖ ≤ 9 / 4 * (P + 36 * m ^ 3 * (ε * G * N)) * ρ ^ 2 := by
  have hm0 : 0 ≤ m := (Nat.cast_nonneg _).trans hm
  obtain ⟨l0, hl0⟩ : ∃ l0, l0 = L.map Complex.ofReal * s0 := ⟨_, rfl⟩
  obtain ⟨l1, hl1⟩ : ∃ l1, l1 = L.map Complex.ofReal * s1 := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ l2, l2 = L.map Complex.ofReal * s2 := ⟨_, rfl⟩
  obtain ⟨-, m1, m2⟩ := tr_map (L.map Complex.ofReal) s0 s1 s2 c0 c1 c2
  rw [← hl0, ← hl1] at m1
  rw [← hl0, ← hl1, ← hl2] at m2
  rw [← hl0] at e0; rw [← hl1] at e1; rw [← hl2] at e2
  have q0 : ∀ a b, ‖l0 a b‖ ≤ 2 * N := fun a b => by
    have h : l0 a b = u0 a b - t0 a b := by rw [e0, Matrix.add_apply, add_sub_cancel_right]
    rw [h]; have := norm_sub_le (u0 a b) (t0 a b); have := a0 a b; have := b0 a b; linarith
  have q1 : ∀ a b, ‖l1 a b‖ ≤ 2 * N * ρ := fun a b => by
    have h : l1 a b = u1 a b - t1 a b := by rw [e1, Matrix.add_apply, add_sub_cancel_right]
    rw [h]; have := norm_sub_le (u1 a b) (t1 a b); have := a1 a b; have := b1 a b
    have : ε * ρ ≤ N * ρ := by gcongr
    linarith
  have q2 : ∀ a b, ‖l2 a b‖ ≤ 2 * N * ρ ^ 2 := fun a b => by
    have h : l2 a b = u2 a b - t2 a b := by rw [e2, Matrix.add_apply, add_sub_cancel_right]
    rw [h]; have := norm_sub_le (u2 a b) (t2 a b); have := a2 a b; have := b2 a b
    have : ε * ρ ^ 2 ≤ N * ρ ^ 2 := by gcongr
    linarith
  have hp := fun a b => tr_pert (l0 := l0) (l1 := l1) (l2 := l2) (t0 := t0) (t1 := t1) (t2 := t2) (c0 := c0) (c1 := c1) (c2 := c2)
    (by positivity : 0 ≤ 2 * N) hε (by linarith : ε ≤ 2 * N) hG hρ q0 q1 q2 b0 b1 b2 g0 g1 g2 a b
  rw [← e0, ← e1, ← e2] at hp
  have fro : ∀ {M : Matrix d d ℂ} {x : ℝ}, 0 ≤ x → (∀ a b, ‖M a b‖ ≤ x) → ‖reM M‖ ≤ m * x := by
    intro M x hx h
    exact n_of_ent hx (fun a b => (Complex.abs_re_le_norm _).trans (h a b)) hm hm
  have hc2 : (Fintype.card d : ℝ) ^ 2 ≤ m ^ 2 := by gcongr
  have reS : ∀ A B : Matrix d d ℂ, reM (A - B) = reM A - reM B := fun A B => by ext i j; simp [reM]
  have reL : ∀ T : Matrix d d ℂ, reM (L.map Complex.ofReal * T * (L.map Complex.ofReal)ᵀ) = L * reM T * Lᵀ := fun T => by
    have : (L.map Complex.ofReal)ᵀ = Lᵀ.map Complex.ofReal := rfl
    rw [this, reM_mul, reM_mul, reM_ofReal, reM_ofReal, imM_ofReal, imM_ofReal, Matrix.zero_mul, Matrix.mul_zero, sub_zero, sub_zero]
  have hE : 0 ≤ ε * G * N := by positivity
  constructor
  · have k1 := low_two (X := reM (tr1 s0 s1 c0 c1)) hL
    rw [← reL, ← m1] at k1
    have k2 := fro (by positivity) fun a b => (hp a b).1
    rw [reS] at k2
    have k3 : ‖reM (tr1 l0 l1 c0 c1)‖ ≤ ‖reM (tr1 u0 u1 c0 c1)‖ + ‖reM (tr1 u0 u1 c0 c1) - reM (tr1 l0 l1 c0 c1)‖ := by
      have := norm_sub_le (reM (tr1 u0 u1 c0 c1)) (reM (tr1 u0 u1 c0 c1) - reM (tr1 l0 l1 c0 c1)); rwa [sub_sub_cancel] at this
    have k4 : m * (9 * (Fintype.card d : ℝ) ^ 2 * (ε * G * (2 * N)) * ρ) ≤ m * (18 * m ^ 2 * (ε * G * (2 * N)) * ρ) := by gcongr; norm_num
    calc _ ≤ 9 / 4 * ‖reM (tr1 l0 l1 c0 c1)‖ := k1
      _ ≤ 9 / 4 * (P * ρ + m * (18 * m ^ 2 * (ε * G * (2 * N)) * ρ)) := by gcongr; linarith
      _ = _ := by ring
  · have k1 := low_two (X := reM (tr2 s0 s1 s2 c0 c1 c2)) hL
    rw [← reL, ← m2] at k1
    have k2 := fro (by positivity) fun a b => (hp a b).2
    rw [reS] at k2
    have k3 : ‖reM (tr2 l0 l1 l2 c0 c1 c2)‖ ≤ ‖reM (tr2 u0 u1 u2 c0 c1 c2)‖ + ‖reM (tr2 u0 u1 u2 c0 c1 c2) - reM (tr2 l0 l1 l2 c0 c1 c2)‖ := by
      have := norm_sub_le (reM (tr2 u0 u1 u2 c0 c1 c2)) (reM (tr2 u0 u1 u2 c0 c1 c2) - reM (tr2 l0 l1 l2 c0 c1 c2)); rwa [sub_sub_cancel] at this
    have k4 : m * (18 * (Fintype.card d : ℝ) ^ 2 * (ε * G * (2 * N)) * ρ ^ 2) ≤ m * (18 * m ^ 2 * (ε * G * (2 * N)) * ρ ^ 2) := by gcongr
    calc _ ≤ 9 / 4 * ‖reM (tr2 l0 l1 l2 c0 c1 c2)‖ := k1
      _ ≤ 9 / 4 * (P * ρ ^ 2 + m * (18 * m ^ 2 * (ε * G * (2 * N)) * ρ ^ 2)) := by gcongr; linarith
      _ = _ := by ring

namespace FM
variable (F : FM) (n : ℕ)

/-- The jet vectors of `Ψ`. -/
noncomputable def ps1 (K D : XR F.R →L[ℂ] XR F.R) (b : WI n) : XR F.R := F.RG n K (D (F.Psi n K b))
noncomputable def ps2 (K D : XR F.R →L[ℂ] XR F.R) (b : WI n) : XR F.R := F.RG n K (D (F.ps1 n K D b))
/-- `(u_a, ψ_b)`. -/
noncomputable def pm (u ψ : WI n → XR F.R) : Matrix (WI n) (WI n) ℂ := Matrix.of fun a b => pair (muR F.R) (u a) (ψ b)

variable {F n} {K Kb D : XR F.R →L[ℂ] XR F.R}

theorem s_eq (hKs : ∀ f g, pair (muR F.R) (K f) g = pair (muR F.R) f (K g)) (hK : F.CG * ‖K‖ ≤ 1 / 2) :
    pm F n (F.Dd n Kb) (F.ps1 n K D) = Q1 F n K Kb D * ZM F n K ∧ pm F n (F.Dd n Kb) (F.ps2 n K D) = Q2 F n K Kb D * ZM F n K := by
  constructor
  · ext a b
    rw [pm, Matrix.of_apply, ps1, ← RG_sym hKs hK, Psi_UZ hK b, map_sum, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
  · ext a b
    rw [pm, Matrix.of_apply, ps2, ← RG_sym hKs hK, ps1, Psi_UZ hK b, map_sum, map_sum, map_sum, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, smul_eq_mul, mul_comm]; rfl

theorem u_split (hKb : KB F Kb) (ψ : WI n → XR F.R) :
    pm F n (F.hb' n) ψ = (F.Lb n Kb).map Complex.ofReal * pm F n (F.Dd n Kb) ψ + Matrix.of fun a b => pair (muR F.R) (F.qp n Kb a) (ψ b - Vre F.k F.R (Kb (ψ b))) := by
  ext a b
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, pm, Matrix.of_apply, hb_split hKb a (ψ b)]; rfl

theorem ps_norm (hK : F.CG * ‖K‖ ≤ 1 / 2) (b : WI n) : ‖F.ps1 n K D b‖ ≤ 4 * F.CG * ‖D‖ ∧ ‖F.ps2 n K D b‖ ≤ 8 * F.CG ^ 2 * ‖D‖ ^ 2 := by
  have hCG := F.CG_nonneg
  have h0 := Psi_norm hK (n := n) b
  have hR := RG_norm (n := n) hK
  have h1 : ‖F.ps1 n K D b‖ ≤ 4 * F.CG * ‖D‖ := by
    calc _ ≤ ‖F.RG n K‖ * (‖D‖ * ‖F.Psi n K b‖) := ((F.RG n K).le_opNorm _).trans (by gcongr; exact D.le_opNorm _)
      _ ≤ (2 * F.CG) * (‖D‖ * 2) := by gcongr
      _ = _ := by ring
  refine ⟨h1, ?_⟩
  calc _ ≤ ‖F.RG n K‖ * (‖D‖ * ‖F.ps1 n K D b‖) := ((F.RG n K).le_opNorm _).trans (by gcongr; exact D.le_opNorm _)
    _ ≤ (2 * F.CG) * (‖D‖ * (4 * F.CG * ‖D‖)) := by gcongr
    _ = _ := by ring

theorem mulS_symm {s : ℝ} (hs : 3 / 2 < s) {R : ℝ} (A : Set E3) (f : shell s A) (p q : XR R) :
    pair (muR R) (mulS hs R A f p) q = pair (muR R) p (mulS hs R A f q) := by
  rw [pair_apply, pair_apply]
  refine integral_congr_ae ?_
  filter_upwards [mulS_ae hs R A f p, mulS_ae hs R A f q] with x h1 h2
  rw [h1, h2]; ring

/-- `H_{(0,Y′)}(v₀+τf) = β⟨Re(Ug C Ugᵗ), Y′⟩`. -/
theorem HX_Y {s : ℝ} (hs : 3 / 2 < s) {k : ℕ} {M : Fin k → Matrix (WI n) (WI n) ℂ} (hMs : ∀ j, (M j)ᵀ = M j) (AR Ab : Set E3) (β lam : ℝ)
    (Kt : XR F.R →L[ℂ] XR F.R) (ξ : Xsp s Ab n) (γ : shell s AR → Fin k → ℝ) (Y : SymF n) (v : shell s AR)
    (hKs : ∀ f g, pair (muR F.R) (F.KV hs n AR Ab Kt ξ v f) g = pair (muR F.R) f (F.KV hs n AR Ab Kt ξ v g)) (hK : F.CG * ‖F.KV hs n AR Ab Kt ξ v‖ ≤ 1 / 2) :
    F.HX hs n M AR Ab β lam Kt ξ γ (WithLp.toLp 2 (WithLp.toLp 2 (0, Y), 0)) v = β * ∑ a, ∑ b, Y.1 (a, b) *
      ((pm F n (F.hb' n) (F.Psi n (F.KV hs n AR Ab Kt ξ v)) * (∑ j, (γ v j : ℂ) • M j) * (pm F n (F.hb' n) (F.Psi n (F.KV hs n AR Ab Kt ξ v)))ᵀ) a b).re := by
  obtain ⟨K, hKe⟩ : ∃ K, K = F.KV hs n AR Ab Kt ξ v := ⟨_, rfl⟩
  rw [HX, ← hKe] 
  rw [← hKe] at hKs hK
  have h1 : F.kap n hs β Ab (WithLp.toLp 2 ((0 : shell s Ab), Y)) = (β : ℂ) • F.hYh n Y := by
    rw [kap_apply]
    change mulS hs F.R Ab 0 + β • F.hYh n Y = _
    rw [map_zero, zero_add]; rfl
  have h2 : ∀ j, (F.LamM n (M j) (dTn (F.Gn n) K (F.kap n hs β Ab (WithLp.toLp 2 ((0 : shell s Ab), Y))))).re =
      β * ∑ a, ∑ b, Y.1 (a, b) * ((pm F n (F.hb' n) (F.Psi n K) * M j * (pm F n (F.hb' n) (F.Psi n K))ᵀ) a b).re := by
    intro j
    have e : dTn (F.Gn n) K ((β : ℂ) • F.hYh n Y) = (β : ℂ) • dTn (F.Gn n) K (F.hYh n Y) := by
      simp only [dTn, mul_smul_comm, smul_mul_assoc]
    rw [h1, e, map_smul, smul_eq_mul, Complex.re_ofReal_mul, LamM_dT hKs hK, hMs, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun b _ => Complex.re_ofReal_mul _ _
  have h3 : ∀ a b, ((pm F n (F.hb' n) (F.Psi n K) * (∑ j, (γ v j : ℂ) • M j) * (pm F n (F.hb' n) (F.Psi n K))ᵀ) a b).re =
      ∑ j, γ v j * ((pm F n (F.hb' n) (F.Psi n K) * M j * (pm F n (F.hb' n) (F.Psi n K))ᵀ) a b).re := by
    intro a b
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
  simp_rw [h3]
  have h4 : ∀ j, γ v j * ((F.LamM n (M j) (dTn (F.Gn n) K (F.kap n hs β Ab (WithLp.toLp 2 ((0 : shell s Ab), Y))))).re +
      lam * (0 : EuclideanSpace ℝ (Fin k)) j) = ∑ a, ∑ b, β * (Y.1 (a, b) * (γ v j * ((pm F n (F.hb' n) (F.Psi n K) * M j * (pm F n (F.hb' n) (F.Psi n K))ᵀ) a b).re)) := by
    intro j
    rw [h2, PiLp.zero_apply, mul_zero, add_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  refine (Finset.sum_congr rfl fun j _ => h4 j).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

/-- `λγ_j = H_{(0,ε_j)}`. -/
theorem HX_c {s : ℝ} (hs : 3 / 2 < s) {k : ℕ} (M : Fin k → Matrix (WI n) (WI n) ℂ) (AR Ab : Set E3) (β lam : ℝ)
    (Kt : XR F.R →L[ℂ] XR F.R) (ξ : Xsp s Ab n) (γ : shell s AR → Fin k → ℝ) (j : Fin k) :
    F.HX hs n M AR Ab β lam Kt ξ γ (WithLp.toLp 2 (0, EuclideanSpace.single j 1)) = fun v => lam * γ v j := by
  haveI := F.XR_nontrivial
  funext v
  rw [HX, Finset.sum_eq_single j]
  · change γ v j * ((F.LamM n (M j) (dTn (F.Gn n) _ (F.kap n hs β Ab 0))).re + lam * (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin k)) j) = _
    rw [map_zero, dTn_zero, map_zero, Complex.zero_re, zero_add]; simp; ring
  · intro i _ hij
    change γ v i * ((F.LamM n (M i) (dTn (F.Gn n) _ (F.kap n hs β Ab 0))).re + lam * (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin k)) i) = _
    rw [map_zero, dTn_zero, map_zero, Complex.zero_re, zero_add]; simp [hij]
  · simp

end FM
end PaperVerify.IM8

#print axioms PaperVerify.IM8.strip_L
#print axioms PaperVerify.IM8.FM.HX_Y
