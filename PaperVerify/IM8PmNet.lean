import PaperVerify.IM8DcTail
import PaperVerify.IM8StTr2

/-!
# Lower bound for the number of low-degree spherical harmonics; maximal separated nets

* `JJ_card`: `l₀ ≤ n` ⇒ `(l₀+1)^4 ≤ 16·|{a : l_a ≤ l₀}|²` (`x^iy^j`, `i, j ≤ l₀/2`, are linearly independent
  on S²);
* `net_ex`: a maximal `n^{-10}`-separated net on a sphere of radius `r ≤ 1` has `≤ 343 n^30` points;
  `Net_ex`: the two nets for the outer shell.
-/

open MeasureTheory Metric Set
open PaperVerify.IM3

namespace PaperVerify.IM8

noncomputable def pij {h : ℕ} (c : Fin (h + 1) × Fin (h + 1) → ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ x, MvPolynomial.C (c x) * MvPolynomial.X 0 ^ (x.1 : ℕ) * MvPolynomial.X 1 ^ (x.2 : ℕ)

theorem pij_eval {h : ℕ} (c : Fin (h + 1) × Fin (h + 1) → ℝ) (y : Fin 3 → ℝ) : MvPolynomial.eval y (pij c) = ∑ x, c x * y 0 ^ (x.1 : ℕ) * y 1 ^ (x.2 : ℕ) := by
  rw [pij, map_sum]; exact Finset.sum_congr rfl fun x _ => by simp

theorem pij_deg {h : ℕ} (c : Fin (h + 1) × Fin (h + 1) → ℝ) : (pij c).totalDegree ≤ 2 * h := by
  rw [pij]
  refine MvPolynomial.totalDegree_finsetSum_le fun x _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (c x)) (MvPolynomial.X (R := ℝ) (0 : Fin 3) ^ (x.1 : ℕ))
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow] at h1
  rw [MvPolynomial.totalDegree_X_pow]
  have := x.1.2; have := x.2.2
  omega

theorem pij_inj {h : ℕ} {c : Fin (h + 1) × Fin (h + 1) → ℝ} (hc : pij c = 0) : c = 0 := by
  classical
  have e : pij c = ∑ x, MvPolynomial.monomial (Finsupp.single (0 : Fin 3) (x.1 : ℕ) + Finsupp.single (1 : Fin 3) (x.2 : ℕ)) (c x) := by
    rw [pij]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one, mul_one]
  funext y
  have h1 := MvPolynomial.ext_iff.mp hc (Finsupp.single (0 : Fin 3) (y.1 : ℕ) + Finsupp.single (1 : Fin 3) (y.2 : ℕ))
  rw [e, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single y] at h1
  · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl] at h1; exact h1
  · intro x _ hxy
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    intro h2
    apply hxy
    have a0 := DFunLike.congr_fun h2 (0 : Fin 3)
    have a1 := DFunLike.congr_fun h2 (1 : Fin 3)
    simp only [Finsupp.add_apply, Finsupp.single_apply] at a0 a1
    simp at a0 a1
    exact Prod.ext (Fin.ext a0) (Fin.ext a1)
  · simp

theorem WI_low (l h : ℕ) (hl : 2 * h ≤ l) : (h + 1) ^ 2 ≤ Fintype.card (WI l) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ (S2 → ℝ), S = Submodule.span ℝ (Set.range fun a : WI l => res (ph a.1 a.2)) := ⟨_, rfl⟩
  haveI : FiniteDimensional ℝ S := by rw [hS]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let T : (Fin (h + 1) × Fin (h + 1) → ℝ) →ₗ[ℝ] S :=
    { toFun := fun c => ⟨polyFun (pij c), by rw [hS]; exact poly_span _ ((pij_deg c).trans hl)⟩
      map_add' := fun c d => by
        apply Subtype.ext; funext η
        change MvPolynomial.eval _ (pij (c + d)) = MvPolynomial.eval _ (pij c) + MvPolynomial.eval _ (pij d)
        rw [pij_eval, pij_eval, pij_eval, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by rw [Pi.add_apply]; ring
      map_smul' := fun r c => by
        apply Subtype.ext; funext η
        change MvPolynomial.eval _ (pij (r • c)) = r * MvPolynomial.eval _ (pij c)
        rw [pij_eval, pij_eval, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul]; ring }
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    apply pij_inj
    refine MvPolynomial.funext_set (fun _ : Fin 3 => Set.Icc (0 : ℝ) (1 / 2)) (fun _ => Set.Icc_infinite (by norm_num)) fun y hy => ?_
    rw [map_zero]
    have h0 := hy 0 (Set.mem_univ _)
    have h1 := hy 1 (Set.mem_univ _)
    simp only [Set.mem_Icc] at h0 h1
    have h2 : 0 ≤ 1 - y 0 ^ 2 - y 1 ^ 2 := by nlinarith
    obtain ⟨η, hη⟩ : ∃ η : E3, η = !₂[y 0, y 1, Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)] := ⟨_, rfl⟩
    have hηn : ‖η‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, hη]
      simp only [Real.norm_eq_abs, sq_abs]
      have : (!₂[y 0, y 1, Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)] : E3) 0 ^ 2 + (!₂[y 0, y 1, Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)] : E3) 1 ^ 2 + (!₂[y 0, y 1, Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2)] : E3) 2 ^ 2 = 1 := by
        change y 0 ^ 2 + y 1 ^ 2 + Real.sqrt (1 - y 0 ^ 2 - y 1 ^ 2) ^ 2 = 1
        rw [Real.sq_sqrt h2]; ring
      rw [this, Real.sqrt_one]
    have h3 := congrArg (fun f : S => (f : S2 → ℝ) ⟨η, by rw [mem_sphere_zero_iff_norm]; exact hηn⟩) hc
    change MvPolynomial.eval (fun i => η i) (pij c) = 0 at h3
    rw [pij_eval] at h3 ⊢
    have e0 : η 0 = y 0 := by rw [hη]; rfl
    have e1 : η 1 = y 1 := by rw [hη]; rfl
    rw [e0, e1] at h3; exact h3
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h1
  have h2 : Module.finrank ℝ S ≤ Fintype.card (WI l) := by rw [hS]; exact finrank_range_le_card _
  calc (h + 1) ^ 2 = (h + 1) * (h + 1) := pow_two _
    _ ≤ _ := h1.trans h2

theorem JJ_card {n l0 : ℕ} (hl : l0 ≤ n) : ((l0 : ℝ) + 1) ^ 4 ≤ 16 * (Fintype.card (FM.JJ n l0) : ℝ) ^ 2 := by
  classical
  have h1 := WI_low l0 (l0 / 2) (by omega)
  have h2 : Fintype.card (WI l0) ≤ Fintype.card (FM.JJ n l0) := by
    refine Fintype.card_le_of_injective (fun a : WI l0 => (⟨⟨⟨a.1, by have := a.1.2; omega⟩, a.2⟩, by have := a.1.2; change (a.1 : ℕ) ≤ l0; omega⟩ : FM.JJ n l0)) ?_
    rintro ⟨⟨a, ha⟩, i⟩ ⟨⟨a', ha'⟩, i'⟩ h
    simp only [Subtype.mk.injEq, Sigma.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    cases h2; rfl
  have h3 : ((l0 : ℝ) + 1) ≤ 2 * (((l0 / 2 : ℕ) : ℝ) + 1) := by
    have : l0 + 1 ≤ 2 * (l0 / 2 + 1) := by omega
    exact_mod_cast this
  have h4 : ((((l0 / 2 : ℕ) : ℝ) + 1)) ^ 2 ≤ Fintype.card (FM.JJ n l0) := by exact_mod_cast h1.trans h2
  calc ((l0 : ℝ) + 1) ^ 4 ≤ (2 * (((l0 / 2 : ℕ) : ℝ) + 1)) ^ 4 := by gcongr
    _ = 16 * ((((l0 / 2 : ℕ) : ℝ) + 1) ^ 2) ^ 2 := by ring
    _ ≤ _ := by gcongr

/-! ### Nets -/

theorem sep_card {δ : ℝ} (hδ : 0 < δ) {T : Finset E3} (h1 : ∀ w ∈ T, ‖w‖ ≤ 1) (h2 : ∀ w ∈ T, ∀ w' ∈ T, w' ≠ w → δ ≤ dist w w') : T.card ≤ (2 * ⌈2 / δ⌉₊ + 1) ^ 3 := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 / δ⌉₊ := ⟨_, rfl⟩
  have hKl : 2 / δ ≤ K := by rw [hK]; exact Nat.le_ceil _
  rw [← hK]
  obtain ⟨f, hf⟩ : ∃ f : E3 → Fin 3 → ℤ, f = fun w i => ⌊w i * (2 / δ)⌋ := ⟨_, rfl⟩
  have hc := Finset.card_le_card_of_injOn (s := T) (t := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(K : ℤ)) K) f (fun w hw => by
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      have a1 : |w i| ≤ 1 := (PiLp.norm_apply_le w i).trans (h1 w hw)
      have a2 : |w i * (2 / δ)| ≤ K := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / δ)]
        calc _ ≤ 1 * (2 / δ) := by gcongr
          _ ≤ K := by linarith
      rw [abs_le] at a2
      rw [Finset.mem_Icc, hf]
      constructor
      · rw [Int.le_floor]; push_cast; exact a2.1
      · have := (Int.floor_le (w i * (2 / δ))).trans a2.2
        exact_mod_cast this) (fun w hw w' hw' hww => by
      by_contra hne
      have a1 := h2 w hw w' hw' (Ne.symm hne)
      have a2 : ∀ i, |w i - w' i| ≤ δ / 2 := by
        intro i
        have b1 : ⌊w i * (2 / δ)⌋ = ⌊w' i * (2 / δ)⌋ := by have := congrFun hww i; rwa [hf] at this
        have b2 := Int.abs_sub_lt_one_of_floor_eq_floor b1
        rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / δ)] at b2
        have b3 : |w i - w' i| * (2 / δ) = |w i - w' i| * 2 / δ := by ring
        rw [b3, div_lt_one hδ] at b2; linarith
      rw [dist_eq_norm] at a1
      have a3 : ‖w - w'‖ ^ 2 ≤ 3 * (δ / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have c : ∀ i, ‖(w - w') i‖ ^ 2 ≤ (δ / 2) ^ 2 := fun i => by
          rw [Real.norm_eq_abs]; have := a2 i; change |w i - w' i| ^ 2 ≤ _; gcongr
        have := c 0; have := c 1; have := c 2; linarith
      have a4 : δ ^ 2 ≤ ‖w - w'‖ ^ 2 := by gcongr
      nlinarith [sq_pos_of_pos hδ])
  refine hc.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1; omega

theorem max_net {δ : ℝ} (hδ : 0 < δ) {S : Set E3} (hS : ∀ x ∈ S, ‖x‖ ≤ 1) : ∃ T : Finset E3, (∀ w ∈ T, w ∈ S) ∧ (∀ w ∈ T, ∀ w' ∈ T, w' ≠ w → δ ≤ dist w w') ∧
    (∀ x ∈ S, ∃ w ∈ T, dist w x ≤ δ) ∧ T.card ≤ (2 * ⌈2 / δ⌉₊ + 1) ^ 3 := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, P = fun k => ∃ T : Finset E3, (∀ w ∈ T, w ∈ S) ∧ (∀ w ∈ T, ∀ w' ∈ T, w' ≠ w → δ ≤ dist w w') ∧ T.card = k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = (2 * ⌈2 / δ⌉₊ + 1) ^ 3 := ⟨_, rfl⟩
  have hb : ∀ k, P k → k ≤ B := by
    intro k hk; rw [hP] at hk
    obtain ⟨T, a1, a2, rfl⟩ := hk
    rw [hB]; exact sep_card hδ (fun w hw => hS w (a1 w hw)) a2
  have h0 : P 0 := by rw [hP]; exact ⟨∅, by simp, by simp, rfl⟩
  have h1 := Nat.findGreatest_spec (P := P) (Nat.zero_le B) h0
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest P B := ⟨_, rfl⟩
  rw [← hk] at h1
  have h1' := h1
  rw [hP] at h1'
  obtain ⟨T, a1, a2, a3⟩ := h1'
  refine ⟨T, a1, a2, fun x hx => ?_, by rw [a3, ← hB]; exact hb k h1⟩
  by_contra hne
  push_neg at hne
  have hxT : x ∉ T := fun h => absurd (hne x h) (by rw [dist_self]; exact not_lt.mpr hδ.le)
  have h2 : P (k + 1) := by
    rw [hP]
    refine ⟨insert x T, fun w hw => ?_, fun w hw w' hw' hww => ?_, by rw [Finset.card_insert_of_notMem hxT, a3]⟩
    · rcases Finset.mem_insert.mp hw with rfl | h
      · exact hx
      · exact a1 w h
    · rcases Finset.mem_insert.mp hw with rfl | h <;> rcases Finset.mem_insert.mp hw' with rfl | h'
      · exact absurd rfl hww
      · rw [dist_comm]; exact (hne w' h').le
      · exact (hne w h).le
      · exact a2 w h w' h' hww
  have h3 := Nat.le_findGreatest (hb _ h2) h2
  omega

theorem net_ex {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) : ∃ T : Finset E3, (∀ w ∈ T, ‖w‖ = r) ∧ (∀ w ∈ T, ∀ w' ∈ T, w' ≠ w → (n : ℝ) ^ (-10 : ℤ) ≤ dist w w') ∧
    (∀ x : E3, ‖x‖ = r → ∃ w ∈ T, dist w x ≤ (n : ℝ) ^ (-10 : ℤ)) ∧ (T.card : ℝ) ≤ 343 * (n : ℝ) ^ 30 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ : 0 < (n : ℝ) ^ (-10 : ℤ) := by positivity
  obtain ⟨T, a1, a2, a3, a4⟩ := max_net hδ (S := {x : E3 | ‖x‖ = r}) (fun x hx => le_of_eq_of_le hx hr)
  refine ⟨T, a1, a2, a3, ?_⟩
  have h1 : 2 / (n : ℝ) ^ (-10 : ℤ) = 2 * (n : ℝ) ^ 10 := by rw [_root_.zpow_neg, div_inv_eq_mul]; norm_cast
  have h2 : ((⌈2 / (n : ℝ) ^ (-10 : ℤ)⌉₊ : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ 10 := by
    rw [h1]
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (n : ℝ) ^ 10)
    have : 1 ≤ (n : ℝ) ^ 10 := one_le_pow₀ hn1
    linarith
  have h3 : (T.card : ℝ) ≤ (2 * ((⌈2 / (n : ℝ) ^ (-10 : ℤ)⌉₊ : ℕ) : ℝ) + 1) ^ 3 := by exact_mod_cast a4
  have h4 : 1 ≤ (n : ℝ) ^ 10 := one_le_pow₀ hn1
  calc (T.card : ℝ) ≤ _ := h3
    _ ≤ (2 * (3 * (n : ℝ) ^ 10) + (n : ℝ) ^ 10) ^ 3 := by gcongr
    _ = _ := by ring

theorem Net_ex {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) {n : ℕ} (hn : 8 ≤ n) : ∃ N₁ N₂ : Finset E3, FM.Net R 343 30 n N₁ N₂ := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 : (2 : ℝ) / n ≤ 1 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have a2 : 0 < (2 : ℝ) / n := by positivity
  have a3 : ((n : ℝ) ^ 5)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; apply inv_anti₀ (by norm_num)
    calc (4 : ℝ) ≤ n ^ 1 := by linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have a4 : 0 < ((n : ℝ) ^ 5)⁻¹ := by positivity
  have r1 : 0 ≤ R * (1 - 2 / n) := mul_nonneg hR.le (by linarith)
  have r2 : 0 ≤ R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹) := mul_nonneg hR.le (by linarith)
  have r3 : R * (1 - 2 / n) ≤ 1 := mul_le_one₀ hR1 (by linarith) (by linarith)
  have r4 : R * (1 - 2 / n - ((n : ℝ) ^ 5)⁻¹) ≤ 1 := mul_le_one₀ hR1 (by linarith) (by linarith)
  obtain ⟨N₁, b1, b2, b3, b4⟩ := net_ex (n := n) (by omega) r1 r3
  obtain ⟨N₂, c1, c2, c3, c4⟩ := net_ex (n := n) (by omega) r2 r4
  exact ⟨N₁, N₂, ⟨b1, c1, b2, c2, b3, c3, b4, c4⟩⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.JJ_card
#print axioms PaperVerify.IM8.Net_ex
