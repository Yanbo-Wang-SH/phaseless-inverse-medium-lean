import PaperVerify.IM8TrFinal

/-!
# Final assembly of lem:trace

* `tensor_low`: the trace lower bound used twice: `|T(z)NT(w)ᵗ| ≤ Λ` (for all `z,w` on the two spheres) implies
  `‖N‖_F² ≤ e^{4p₁}(8πΛ)²`;
* **`lem_trace`**.
-/

open Matrix Metric Set MeasureTheory
open PaperVerify.IM3

namespace PaperVerify.IM8

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

theorem tensor_low {R d C₀ : ℝ} {a n : ℕ} {p₁ ρ₁ ρ₂ : ℝ} {N₁ N₂ : Finset E3} {T : E3 → p ⊕ q → ℝ} {Fc : ℝ → p → (Fin 3 → ℂ) → ℂ}
    (hR : 0 < R) (HT : TraceHyp R d C₀ a n p₁ ρ₁ ρ₂ N₁ N₂ T Fc) (N : Matrix (p ⊕ q) (p ⊕ q) ℝ) {Λ : ℝ}
    (hΛ : ∀ z w : E3, (‖z‖ = ρ₁ ∨ ‖z‖ = ρ₂) → (‖w‖ = ρ₁ ∨ ‖w‖ = ρ₂) → |T z ⬝ᵥ (N *ᵥ T w)| ≤ Λ) :
    fs N ≤ Real.exp (4 * p₁) * (8 * Real.pi * Λ) ^ 2 := by
  have hr1 : 0 < ρ₁ := by linarith [HT.r1.1]
  have hr2 : 0 < ρ₂ := by linarith [HT.r2.1]
  have hs1 : ∀ η : S2, ‖ρ₁ • (η : E3)‖ = ρ₁ := fun η => by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr1]
  have hs2 : ∀ η : S2, ‖ρ₂ • (η : E3)‖ = ρ₂ := fun η => by rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr2]
  have hpi := Real.pi_pos
  have he : Real.exp (2 * p₁) * Real.exp (-(2 * p₁)) = 1 := by rw [← Real.exp_add]; simp
  have he0 := Real.exp_pos (2 * p₁)
  have inv_low : ∀ b : p ⊕ q → ℝ, ∀ X : ℝ, Real.exp (-(2 * p₁)) * (b ⬝ᵥ b) ≤ X → b ⬝ᵥ b ≤ Real.exp (2 * p₁) * X := by
    intro b X h
    have := mul_le_mul_of_nonneg_left h he0.le
    rwa [← mul_assoc, he, one_mul] at this
  -- for fixed w
  have h1 : ∀ w : E3, (‖w‖ = ρ₁ ∨ ‖w‖ = ρ₂) → (N *ᵥ T w) ⬝ᵥ (N *ᵥ T w) ≤ Real.exp (2 * p₁) * (4 * Real.pi * (2 * Λ ^ 2)) := by
    intro w hw
    refine inv_low _ _ ((HT.low _).trans (int_le (fun η => ?_) fun η => by positivity))
    have f1 := hΛ (ρ₁ • (η : E3)) w (Or.inl (hs1 η)) hw
    have f2 := hΛ (ρ₂ • (η : E3)) w (Or.inr (hs2 η)) hw
    have g1 : (T (ρ₁ • (η : E3)) ⬝ᵥ (N *ᵥ T w)) ^ 2 ≤ Λ ^ 2 := by rw [← sq_abs]; gcongr
    have g2 : (T (ρ₂ • (η : E3)) ⬝ᵥ (N *ᵥ T w)) ^ 2 ≤ Λ ^ 2 := by rw [← sq_abs]; gcongr
    linarith
  have hci : ∀ ρ, ρ = ρ₁ ∨ ρ = ρ₂ → ∀ b : p ⊕ q → ℝ, Integrable (fun η : S2 => (T (ρ • (η : E3)) ⬝ᵥ b) ^ 2) sigma2 := by
    intro ρ hρ b
    refine integrable_S2 (Continuous.pow ?_ 2)
    unfold dotProduct
    exact continuous_finsetSum _ fun j _ => (HT.cont ρ hρ j).mul continuous_const
  have h2 : fs N ≤ Real.exp (2 * p₁) * ∑ i, ∫ η : S2, ((T (ρ₁ • (η : E3)) ⬝ᵥ N i) ^ 2 + (T (ρ₂ • (η : E3)) ⬝ᵥ N i) ^ 2) ∂sigma2 := by
    rw [fs, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := inv_low (N i) _ (HT.low (N i))
    refine le_trans (le_of_eq ?_) this
    simp [dotProduct, pow_two]
  have h3 : ∑ i, ∫ η : S2, ((T (ρ₁ • (η : E3)) ⬝ᵥ N i) ^ 2 + (T (ρ₂ • (η : E3)) ⬝ᵥ N i) ^ 2) ∂sigma2 =
      ∫ η : S2, (((N *ᵥ T (ρ₁ • (η : E3))) ⬝ᵥ (N *ᵥ T (ρ₁ • (η : E3)))) + ((N *ᵥ T (ρ₂ • (η : E3))) ⬝ᵥ (N *ᵥ T (ρ₂ • (η : E3))))) ∂sigma2 := by
    rw [← integral_finsetSum (μ := sigma2) (f := fun i (η : S2) => (T (ρ₁ • (η : E3)) ⬝ᵥ N i) ^ 2 + (T (ρ₂ • (η : E3)) ⬝ᵥ N i) ^ 2) _
      fun i _ => by exact (hci _ (Or.inl rfl) (N i)).add (hci _ (Or.inr rfl) (N i))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [dotProduct]
      exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm, pow_two]; rfl
    · rw [dotProduct]
      exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm, pow_two]; rfl
  have h4 : ∫ η : S2, (((N *ᵥ T (ρ₁ • (η : E3))) ⬝ᵥ (N *ᵥ T (ρ₁ • (η : E3)))) + ((N *ᵥ T (ρ₂ • (η : E3))) ⬝ᵥ (N *ᵥ T (ρ₂ • (η : E3))))) ∂sigma2 ≤
      4 * Real.pi * (2 * (Real.exp (2 * p₁) * (4 * Real.pi * (2 * Λ ^ 2)))) := by
    refine int_le (fun η => ?_) fun η => ?_
    · have := h1 _ (Or.inl (hs1 η)); have := h1 _ (Or.inr (hs2 η)); linarith
    · rw [← nm_sq, ← nm_sq]; positivity
  rw [h3] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left h4 he0.le).trans (le_of_eq ?_))
  have : Real.exp (4 * p₁) = Real.exp (2 * p₁) * Real.exp (2 * p₁) := by rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

set_option maxHeartbeats 1000000 in
/-- **lem:trace**. -/
theorem lem_trace {R d C₀ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hd : 0 < d) (hC₀ : 1 ≤ C₀) (a : ℕ) : ∃ (K : ℝ) (n₀ : ℕ), 1 ≤ K ∧ ∀ n ≥ n₀,
    ∀ (p q : Type) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q], ∀ p₁ p₂ p₂₃ p₂₈ : ℝ, 0 ≤ p₁ → K * (1 + p₁ + Real.log n) ≤ p₂ → p₂ ≤ n → K * p₂ * Real.log n ≤ p₂₃ → K * p₂₃ ≤ p₂₈ →
    ∀ (ρ₁ ρ₂ : ℝ) (N₁ N₂ : Finset E3) (T : E3 → p ⊕ q → ℝ) (Fc : ℝ → p → (Fin 3 → ℂ) → ℂ),
      TraceHyp R d C₀ a n p₁ ρ₁ ρ₂ N₁ N₂ T Fc →
    ∀ N : Matrix (p ⊕ q) (p ⊕ q) ℝ, Nᵀ = N → (∀ i j, N (Sum.inr i) (Sum.inr j) = 0) → ∀ η : ℝ, 0 ≤ η →
      (∀ w, (w ∈ N₁ ∨ w ∈ N₂) → ∀ z : E3, (‖z‖ = ρ₁ ∨ ‖z‖ = ρ₂) → dist z w ≤ 10 * (n : ℝ) ^ (-3 : ℤ) → |T z ⬝ᵥ (N *ᵥ T w)| ≤ η) →
      Real.sqrt (fs N) ≤ Real.exp p₂₈ * η := by
  classical
  obtain ⟨K₁, n₁, hK₁, Hcap⟩ := cap_low hR hR1 hd hC₀ a
  have hlC : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have haa : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨K₁ + 20 * (Real.log C₀ + a + 10), max n₁ 24, by nlinarith, ?_⟩
  intro n hn p q _ _ _ _ p₁ p₂ p₂₃ p₂₈ hp1 h1 hp2n h2 h3 ρ₁ ρ₂ N₁ N₂ T Fc HT N hNs hN0 η hη hS
  obtain ⟨K, hK⟩ : ∃ K, K = K₁ + 20 * (Real.log C₀ + a + 10) := ⟨_, rfl⟩
  rw [← hK] at h1 h2 h3
  have hKK : K₁ ≤ K := by rw [hK]; nlinarith
  have hK200 : 20 * (Real.log C₀ + a + 10) ≤ K := by rw [hK]; linarith
  have hn24 : (24 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := Real.log n with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hn0]; have := Real.exp_one_lt_d9; linarith
  have hS0 : 0 ≤ 1 + p₁ + L := by linarith
  have hKpos : 0 < K := by linarith
  have hp2 : K ≤ p₂ := by nlinarith
  have hp2S : 1 + p₁ + L ≤ p₂ := by nlinarith
  have hp23 : K * p₂ ≤ p₂₃ := by
    have h0 : 0 ≤ K * p₂ := by first | positivity | nlinarith
    calc K * p₂ = K * p₂ * 1 := (mul_one _).symm
      _ ≤ K * p₂ * L := by gcongr
      _ ≤ _ := h2
  obtain ⟨v, hv⟩ : ∃ v, v = (n : ℝ) ^ (-3 : ℤ) := ⟨_, rfl⟩
  have hv0 : 0 < v := by rw [hv]; positivity
  have hvn : v * (n : ℝ) ^ 3 = 1 := by rw [hv, _root_.zpow_neg, ← zpow_natCast]; exact inv_mul_cancel₀ (by positivity)
  have hr1 : 0 < ρ₁ := by linarith [HT.r1.1]
  have hr2 : 0 < ρ₂ := by linarith [HT.r2.1]
  -- block decomposition
  set B : E3 → p → ℝ := fun z i => T z (Sum.inl i) with hB
  set N11 : Matrix p p ℝ := Matrix.of fun i j => N (Sum.inl i) (Sum.inl j) with hN11
  set N12 : Matrix p q ℝ := Matrix.of fun i j => N (Sum.inl i) (Sum.inr j) with hN12
  set A : E3 → p → ℝ := fun z => (1 / 2 : ℝ) • (N11 *ᵥ B z) + N12 *ᵥ (fun j => T z (Sum.inr j)) with hA
  have hsym : ∀ i j, N i j = N j i := fun i j => by
    have := congrFun (congrFun hNs i) j
    simp only [Matrix.transpose_apply] at this
    exact this.symm
  have hsplit : ∀ z w, T z ⬝ᵥ (N *ᵥ T w) = A z ⬝ᵥ B w + B z ⬝ᵥ A w := by
    intro z w
    have h11 : N11ᵀ = N11 := by ext i j; exact hsym _ _
    have := trace_split N11 N12 h11 (B z) (B w) (fun j => T z (Sum.inr j)) (fun j => T w (Sum.inr j))
    beta_reduce at this
    rw [← this]
    have hs' : ∀ a j, N (Sum.inr a) (Sum.inl j) = N (Sum.inl j) (Sum.inr a) := fun a j => hsym _ _
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, hN0, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, mul_add,
      Finset.sum_add_distrib, hB, hN11, hN12, Matrix.of_apply, Matrix.transpose_apply, hs']
    try ring
  -- cap
  set Z : {u : E3 // ‖u‖ = 1} → Set E3 := fun x => {z | ∃ ρ, (ρ = ρ₁ ∨ ρ = ρ₂) ∧ ‖z‖ = ρ ∧ dist z (ρ • x.1) ≤ ρ * v} with hZ
  set Zs : {u : E3 // ‖u‖ = 1} → Set E3 := fun x => {z | (z ∈ N₁ ∨ z ∈ N₂) ∧ ∃ ρ, (ρ = ρ₁ ∨ ρ = ρ₂) ∧ ‖z‖ = ρ ∧ dist z (ρ • x.1) ≤ R * v / 20} with hZs
  have hρR : ∀ ρ, (ρ = ρ₁ ∨ ρ = ρ₂) → R / 2 ≤ ρ ∧ ρ ≤ R := by rintro ρ (rfl | rfl); exacts [HT.r1, HT.r2]
  obtain ⟨X, hX⟩ : ∃ X, X = C₀ * (n : ℝ) ^ a := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; have : (1 : ℝ) ≤ (n : ℝ) ^ a := one_le_pow₀ (by linarith)
                         nlinarith
  have hcp : (Fintype.card p : ℝ) ≤ X := by
    refine le_trans ?_ (HT.card.trans hX.ge)
    rw [Fintype.card_sum]; push_cast; have : (0 : ℝ) ≤ Fintype.card q := Nat.cast_nonneg _
    linarith
  set β := X * Real.exp p₁ with hβ
  have hβ1 : 1 ≤ β := by rw [hβ]; have := Real.one_le_exp hp1; nlinarith
  have hBb : ∀ z : E3, (‖z‖ = ρ₁ ∨ ‖z‖ = ρ₂) → nm (B z) ≤ β := by
    intro z hz
    refine (nm_le_of_abs (Real.exp_pos p₁).le fun i => HT.bd z hz _).trans ?_
    rw [hβ]; exact mul_le_mul_of_nonneg_right hcp (Real.exp_pos _).le
  have hZsph : ∀ x, ∀ z ∈ Z x, ‖z‖ = ρ₁ ∨ ‖z‖ = ρ₂ := by
    rintro x z ⟨ρ, h | h, hz, -⟩
    · exact Or.inl (hz.trans h)
    · exact Or.inr (hz.trans h)
  have hR20 : ∀ ρ, (ρ = ρ₁ ∨ ρ = ρ₂) → R * v / 20 ≤ ρ * v / 10 := fun ρ hρ => by have := (hρR ρ hρ).1; nlinarith
  have hsub : ∀ x, Zs x ⊆ Z x := by
    rintro x z ⟨-, ρ, hρ, hz, hd⟩
    refine ⟨ρ, hρ, hz, ?_⟩
    have := hR20 ρ hρ
    have h5 : 0 ≤ ρ * v := mul_nonneg (by have := (hρR ρ hρ).1; linarith) hv0.le
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 13 * n ^ 3 := ⟨_, rfl⟩
  have hMr : (M : ℝ) = 13 * (n : ℝ) ^ 3 := by rw [hM]; push_cast; ring
  have hM0 : 0 < M := by rw [hM]; have : 0 < n := by exact_mod_cast hn0
                         positivity
  have hvM : 4 * Real.pi ≤ v * M := by
    rw [hMr]; have := Real.pi_lt_d2; nlinarith
  have hxne : Nonempty {u : E3 // ‖u‖ = 1} := by
    obtain ⟨u, hu, -⟩ := exists_perp 0 0; exact ⟨⟨u, hu⟩⟩
  obtain ⟨x0⟩ := hxne
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.exp (-p₂₃) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact Real.exp_pos _
  have hG1 : (1 : ℝ) ≤ 2 * X := by linarith
  obtain ⟨Kk, hKk, hKb⟩ := skew_global Z Zs A B (σ := σ) (β := β) (η := η) (G := 2 * X) hσ0 hη hG1 (by linarith)
    (fun x z hz => hBb z (hZsph x z hz)) hsub (by
      intro x
      refine ⟨(N₁ ∪ N₂).filter (· ∈ Zs x), fun w hw => (Finset.mem_filter.mp hw).2, ?_, ?_⟩
      · have h5 : ((N₁ ∪ N₂).filter (· ∈ Zs x)).card ≤ N₁.card + N₂.card := (Finset.card_filter_le _ _).trans (Finset.card_union_le _ _)
        have h6 : (((N₁ ∪ N₂).filter (· ∈ Zs x)).card : ℝ) ≤ N₁.card + N₂.card := by exact_mod_cast h5
        have := HT.c1; have := HT.c2; rw [← hX] at *; linarith
      · rw [hσ]
        refine Hcap n ((le_max_left _ _).trans hn) p q p₁ p₂ p₂₃ hp1 (le_trans (by gcongr <;> first | positivity | linarith) h1) hp2n (le_trans (by gcongr <;> first | positivity | linarith) h2) ρ₁ ρ₂ N₁ N₂ T Fc HT x.1 x.2 _ ?_ ?_
        · intro w hw hwd
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hw, Or.inl hw, ρ₁, Or.inl rfl, HT.s1 w hw, by rw [hv]; exact hwd⟩
        · intro w hw hwd
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hw, Or.inr hw, ρ₂, Or.inr rfl, HT.s2 w hw, by rw [hv]; exact hwd⟩)
    (by
      intro x z hz w hw
      rw [← hsplit]
      refine hS w hw.1 z (hZsph x z hz) ?_
      obtain ⟨ρ, hρ, -, hd1⟩ := hz
      obtain ⟨ρ', hρ', -, hd2⟩ := hsub x hw
      have e1 : dist (ρ • x.1) (ρ' • x.1) = |ρ - ρ'| := by
        erw [dist_eq_norm, ← sub_smul, norm_smul, x.2, mul_one, Real.norm_eq_abs]
      have e2 : |ρ - ρ'| ≤ v := by
        have := HT.r12; rw [← hv] at this
        rcases hρ with rfl | rfl <;> rcases hρ' with rfl | rfl
        · simp [hv0.le]
        · exact this
        · rw [abs_sub_comm]; exact this
        · simp [hv0.le]
      have h5 := dist_triangle z (ρ • x.1) w
      have h6 := dist_triangle (ρ • x.1) (ρ' • x.1) w
      rw [dist_comm (ρ' • x.1) w] at h6
      have h7 : ρ * v ≤ 1 * v := by have := (hρR ρ hρ).2; gcongr; linarith
      have h8 : ρ' * v ≤ 1 * v := by have := (hρR ρ' hρ').2; gcongr; linarith
      rw [← hv]; linarith)
    x0 M (by
      intro y
      obtain ⟨c, c0, cM, hc⟩ := unit_chain hM0 hvM x0 y
      refine ⟨c, c0, cM, fun i z hz => ?_⟩
      obtain ⟨-, ρ, hρ, hzn, hd⟩ := hz
      refine ⟨ρ, hρ, hzn, ?_⟩
      have h5 := dist_triangle z (ρ • (c i).1) (ρ • (c (i + 1)).1)
      have hρ0 : 0 ≤ ρ := by have := (hρR ρ hρ).1; linarith
      have h6 : dist (ρ • (c i).1) (ρ • (c (i + 1)).1) ≤ ρ * (v / 2) := by
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hρ0]; exact mul_le_mul_of_nonneg_left (hc i) hρ0
      have := hR20 ρ hρ
      nlinarith)
  -- global bound
  set E1 := E0 (2 * X) σ β η + M * (σ⁻¹ * (2 * X * (2 * E0 (2 * X) σ β η))) * β with hE1
  have hcov : ∀ z : E3, (‖z‖ = ρ₁ ∨ ‖z‖ = ρ₂) → ∃ x, z ∈ Z x := by
    intro z hz
    have key : ∀ ρ, (ρ = ρ₁ ∨ ρ = ρ₂) → ‖z‖ = ρ → ∃ x, z ∈ Z x := by
      intro ρ hρ hzρ
      have hρ0 : 0 < ρ := by have := (hρR ρ hρ).1; linarith
      refine ⟨⟨ρ⁻¹ • z, by rw [norm_smul, hzρ, norm_inv, Real.norm_eq_abs, abs_of_pos hρ0, inv_mul_cancel₀ hρ0.ne']⟩, ρ, hρ, hzρ, ?_⟩
      (try simp only [])
      erw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, dist_self]; positivity
    rcases hz with h | h
    · exact key _ (Or.inl rfl) h
    · exact key _ (Or.inr rfl) h
  have hE00 : 0 ≤ E0 (2 * X) σ β η := by unfold E0; have := inv_pos.mpr hσ0; positivity
  have hE10 : 0 ≤ E1 := by have := inv_pos.mpr hσ0; positivity
  have hten : ∀ z w : E3, (‖z‖ = ρ₁ ∨ ‖z‖ = ρ₂) → (‖w‖ = ρ₁ ∨ ‖w‖ = ρ₂) → |T z ⬝ᵥ (N *ᵥ T w)| ≤ 2 * E1 * β := by
    intro z w hz hw
    obtain ⟨x, hx⟩ := hcov z hz
    obtain ⟨y, hy⟩ := hcov w hw
    have h5 := hKb x z hx
    have h6 := hKb y w hy
    have h7 := skew_kills Kk hKk (B z) (B w) (A z - Kkᵀ *ᵥ B z) (A w - Kkᵀ *ᵥ B w)
    rw [add_sub_cancel, add_sub_cancel] at h7
    rw [hsplit, h7]
    refine (abs_add_le _ _).trans ?_
    have h8 := (dot_le (A z - Kkᵀ *ᵥ B z) (B w)).trans (mul_le_mul h5 (hBb w hw) (nm_nonneg _) hE10)
    have h9 := (dot_le (B z) (A w - Kkᵀ *ᵥ B w)).trans (mul_le_mul (hBb z hz) h6 (nm_nonneg _) (by positivity))
    linarith
  have hfin := tensor_low hR HT N hten
  -- numerical part
  have hσi : σ⁻¹ = Real.exp p₂₃ := by rw [hσ, Real.exp_neg, inv_inv]
  have hσi1 : 1 ≤ σ⁻¹ := by rw [hσi]; exact Real.one_le_exp (by nlinarith)
  have hE0b : E0 (2 * X) σ β η ≤ 8 * σ⁻¹ ^ 2 * X ^ 2 * β * η := by
    unfold E0
    have h5 : 1 + σ⁻¹ * β ≤ 2 * (σ⁻¹ * β) := by nlinarith
    calc _ ≤ σ⁻¹ * (2 * X) ^ 2 * η * (2 * (σ⁻¹ * β)) := by gcongr
      _ = _ := by ring
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hE1b : E1 ≤ 40 * M * σ⁻¹ ^ 3 * X ^ 3 * β ^ 2 * η := by
    have h5 : (1 : ℝ) ≤ M * σ⁻¹ * X * β := by
      have a1 : 1 ≤ M * σ⁻¹ := by nlinarith
      have a2 : 1 ≤ M * σ⁻¹ * X := by nlinarith
      nlinarith
    calc E1 = E0 (2 * X) σ β η * (1 + 4 * (M * σ⁻¹ * X * β)) := by rw [hE1]; ring
      _ ≤ (8 * σ⁻¹ ^ 2 * X ^ 2 * β * η) * (5 * (M * σ⁻¹ * X * β)) := by gcongr; linarith
      _ = _ := by ring
  have hbig : Real.exp (2 * p₁) * (8 * Real.pi * (2 * E1 * β)) ≤ Real.exp p₂₈ * η := by
    have h5 : 8 * Real.pi ≤ 26 := by linarith [Real.pi_lt_d2]
    have hXe : X = Real.exp (Real.log C₀ + a * L) := by
      rw [hX, Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul, hL, Real.exp_log hn0]
    have hMe : (M : ℝ) ≤ Real.exp (3 + 3 * L) := by
      rw [hMr, Real.exp_add]
      have e1 : Real.exp (3 * L) = (n : ℝ) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, hL, Real.exp_log hn0]
      rw [e1]
      have e2 : (13 : ℝ) ≤ Real.exp 3 := by
        have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; have := Real.exp_one_gt_d9
        calc (13 : ℝ) ≤ 2.7 ^ 3 := by norm_num
          _ ≤ Real.exp 1 ^ 3 := by gcongr; linarith
      gcongr
    have h2080 : (2080 : ℝ) ≤ Real.exp 8 := by
      have : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; have := Real.exp_one_gt_d9
      calc (2080 : ℝ) ≤ 2.7 ^ 8 := by norm_num
        _ ≤ Real.exp 1 ^ 8 := by gcongr; linarith
    calc _ ≤ Real.exp (2 * p₁) * (26 * (2 * (40 * M * σ⁻¹ ^ 3 * X ^ 3 * β ^ 2 * η) * β)) := by gcongr
      _ = 2080 * (M * (Real.exp (2 * p₁) * (σ⁻¹ ^ 3 * (X ^ 3 * β ^ 3)))) * η := by ring
      _ ≤ Real.exp 8 * (Real.exp (3 + 3 * L) * (Real.exp (2 * p₁) * (σ⁻¹ ^ 3 * (X ^ 3 * β ^ 3)))) * η := by gcongr
      _ = Real.exp (8 + (3 + 3 * L) + 2 * p₁ + 3 * p₂₃ + 6 * (Real.log C₀ + a * L) + 3 * p₁) * η := by
          rw [hσi, hβ, hXe]
          simp only [mul_pow, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 2; push_cast; ring
      _ ≤ _ := by
          gcongr
          have a1 : 6 * (Real.log C₀ + a * L) ≤ 6 * (Real.log C₀ + a) * p₂ := by
            have : L ≤ p₂ := by linarith
            have : 1 ≤ p₂ := by linarith
            nlinarith [mul_nonneg haa (by linarith : 0 ≤ p₂ - L), mul_nonneg hlC (by linarith : 0 ≤ p₂ - 1)]
          have a2 : 20 * (Real.log C₀ + a + 10) * p₂ ≤ p₂₃ := (by gcongr <;> first | positivity | linarith : _ ≤ K * p₂).trans hp23
          have a3 : 200 * p₂₃ ≤ p₂₈ := by
            refine le_trans ?_ h3
            have : 0 ≤ p₂₃ := (mul_nonneg (by linarith) (by linarith) : 0 ≤ K * p₂).trans hp23
            gcongr; linarith
          have hp20 : 0 ≤ p₂ := by linarith
          have a4 : 0 ≤ Real.log C₀ * p₂ := by positivity
          have a5 : 0 ≤ a * p₂ := by positivity
          nlinarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hfin.trans ?_⟩
  have e4 : Real.exp (4 * p₁) * (8 * Real.pi * (2 * E1 * β)) ^ 2 = (Real.exp (2 * p₁) * (8 * Real.pi * (2 * E1 * β))) ^ 2 := by
    rw [mul_pow (Real.exp (2 * p₁)), ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [e4]
  gcongr

end PaperVerify.IM8

#print axioms PaperVerify.IM8.tensor_low
#print axioms PaperVerify.IM8.lem_trace
