import PaperVerify.IM8SobAlg

/-!
# Weighted convolution bound and the weight of the antiperiodic space `X_a` (lem:cgo)

* `weighted_conv`: if the weights `W` (for the target and `v`) and `Wq` (for `q`) satisfy
  `W_m ≤ K(Wq_k + W_{m−k})`, then
  `Σ_m (W_m|Σ_k q_k v_{m−k}|)² ≤ 2K²(Σ W^{−2} + Σ Wq^{−2}) · Σ(Wq|q|)² · Σ(W|v|)²`.
  This is the bound `‖q_j v‖_{X_a} ≤ CM‖v‖_{X_a}` of the paper (`q` periodic, `v` antiperiodic, coefficients given
  by convolution; no algebra property of the antiperiodic space itself is used).
* `japc c m = 1 + Σ(m_i + c_i)²` (`c = e₁/2` gives `1 + |λ_m|²`): `japc_split`
  (`japc(m) ≤ 2(jap2 k + japc(m−k))`), `jap2_le_japc` (`jap2 m ≤ 2(1+|c|²) japc m`, so `Σ japc^{−s}` converges).
-/

open ENNReal

namespace PaperVerify.IM8

variable {d : Type*} [Fintype d]

theorem weighted_conv (W Wq : (d → ℤ) → ℝ≥0∞) (hW0 : ∀ m, W m ≠ 0) (hWt : ∀ m, W m ≠ ⊤)
    (hq0 : ∀ m, Wq m ≠ 0) (hqt : ∀ m, Wq m ≠ ⊤) {K : ℝ≥0∞}
    (hsplit : ∀ m k, W m ≤ K * (Wq k + W (m - k))) (q v : (d → ℤ) → ℂ) :
    ∑' m, (W m * ‖∑' k, q k * v (m - k)‖ₑ) ^ (2 : ℝ) ≤
      2 * K ^ (2 : ℝ) * ((∑' k, (W k)⁻¹ ^ (2 : ℝ)) + ∑' k, (Wq k)⁻¹ ^ (2 : ℝ)) *
        (∑' k, (Wq k * ‖q k‖ₑ) ^ (2 : ℝ)) * (∑' k, (W k * ‖v k‖ₑ) ^ (2 : ℝ)) := by
  set SW := ∑' k, (W k)⁻¹ ^ (2 : ℝ)
  set Sq := ∑' k, (Wq k)⁻¹ ^ (2 : ℝ)
  set Nq := ∑' k, (Wq k * ‖q k‖ₑ) ^ (2 : ℝ)
  set Nv := ∑' k, (W k * ‖v k‖ₑ) ^ (2 : ℝ)
  set X : (d → ℤ) → ℝ≥0∞ := fun m => ∑' k, (Wq k * ‖q k‖ₑ) * ‖v (m - k)‖ₑ
  set Y : (d → ℤ) → ℝ≥0∞ := fun m => ∑' k, (W k * ‖v k‖ₑ) * ‖q (m - k)‖ₑ
  have hpt : ∀ m, W m * ‖∑' k, q k * v (m - k)‖ₑ ≤ K * (X m + Y m) := by
    intro m
    calc W m * ‖∑' k, q k * v (m - k)‖ₑ ≤ W m * ∑' k, ‖q k‖ₑ * ‖v (m - k)‖ₑ := by
          gcongr
          refine (enorm_tsum_le_tsum_enorm).trans (le_of_eq ?_)
          exact tsum_congr fun k => by rw [enorm_mul]
      _ = ∑' k, W m * (‖q k‖ₑ * ‖v (m - k)‖ₑ) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' k, K * (Wq k + W (m - k)) * (‖q k‖ₑ * ‖v (m - k)‖ₑ) :=
          ENNReal.tsum_le_tsum fun k => by gcongr; exact hsplit m k
      _ = K * (X m + ∑' k, ‖q k‖ₑ * (W (m - k) * ‖v (m - k)‖ₑ)) := by
          rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun k => ?_
          ring
      _ = K * (X m + Y m) := by
          congr 2
          exact conv_comm (fun k => ‖q k‖ₑ) (fun k => W k * ‖v k‖ₑ) m
  have l1 : ∀ (V : (d → ℤ) → ℝ≥0∞) (hV0 : ∀ m, V m ≠ 0) (hVt : ∀ m, V m ≠ ⊤) (b : (d → ℤ) → ℝ≥0∞),
      (∑' k, b k) ^ (2 : ℝ) ≤ (∑' k, (V k)⁻¹ ^ (2 : ℝ)) * ∑' k, (V k * b k) ^ (2 : ℝ) := by
    intro V hV0 hVt b
    have e : ∀ k, b k = (V k)⁻¹ * (V k * b k) := fun k => by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (hV0 k) (hVt k), one_mul]
    calc (∑' k, b k) ^ (2 : ℝ) = (∑' k, (V k)⁻¹ * (V k * b k)) ^ (2 : ℝ) := by
          rw [tsum_congr fun k => e k]
      _ ≤ _ := cs_tsum_sq _ _
  have hX : ∑' m, X m ^ (2 : ℝ) ≤ SW * Nv * Nq := by
    refine (young_tsum (fun k => Wq k * ‖q k‖ₑ) (fun k => ‖v k‖ₑ)).trans ?_
    exact mul_le_mul' (l1 W hW0 hWt fun k => ‖v k‖ₑ) le_rfl
  have hY : ∑' m, Y m ^ (2 : ℝ) ≤ Sq * Nq * Nv := by
    refine (young_tsum (fun k => W k * ‖v k‖ₑ) (fun k => ‖q k‖ₑ)).trans ?_
    exact mul_le_mul' (l1 Wq hq0 hqt fun k => ‖q k‖ₑ) le_rfl
  calc ∑' m, (W m * ‖∑' k, q k * v (m - k)‖ₑ) ^ (2 : ℝ)
      ≤ ∑' m, (K * (X m + Y m)) ^ (2 : ℝ) :=
        ENNReal.tsum_le_tsum fun m => ENNReal.rpow_le_rpow (hpt m) (by norm_num)
    _ ≤ ∑' m, K ^ (2 : ℝ) * (2 * (X m ^ (2 : ℝ) + Y m ^ (2 : ℝ))) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        gcongr
        have := ENNReal.rpow_add_le_mul_rpow_add_rpow (X m) (Y m) (p := 2) (by norm_num)
        rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at this
        exact this
    _ = K ^ (2 : ℝ) * 2 * (∑' m, X m ^ (2 : ℝ) + ∑' m, Y m ^ (2 : ℝ)) := by
        rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun m => ?_
        ring
    _ ≤ K ^ (2 : ℝ) * 2 * (SW * Nv * Nq + Sq * Nq * Nv) := by gcongr
    _ = 2 * K ^ (2 : ℝ) * (SW + Sq) * Nq * Nv := by ring

/-- The shifted weight `1 + Σ(m_i + c_i)²`. -/
noncomputable def japc (c : d → ℝ) (m : d → ℤ) : ℝ := 1 + ∑ i, ((m i : ℝ) + c i) ^ 2

theorem japc_pos (c : d → ℝ) (m : d → ℤ) : 0 < japc c m := by unfold japc; positivity

theorem japc_split (c : d → ℝ) (m k : d → ℤ) : japc c m ≤ 2 * (jap2 k + japc c (m - k)) := by
  unfold japc jap2
  have h : ∀ i, ((m i : ℝ) + c i) ^ 2 ≤ 2 * ((k i : ℝ) ^ 2 + ((((m - k) i : ℤ) : ℝ) + c i) ^ 2) := by
    intro i
    simp only [Pi.sub_apply, Int.cast_sub]
    nlinarith [sq_nonneg ((k i : ℝ) - ((m i : ℝ) - k i + c i))]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at this
  nlinarith [Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset d)) => sq_nonneg ((k i : ℝ))]

theorem jap2_le_japc (c : d → ℝ) (m : d → ℤ) :
    jap2 m ≤ 2 * (1 + ∑ i, c i ^ 2) * japc c m := by
  unfold jap2 japc
  have h : ∀ i, ((m i : ℝ)) ^ 2 ≤ 2 * (((m i : ℝ) + c i) ^ 2 + c i ^ 2) := by
    intro i; nlinarith [sq_nonneg ((m i : ℝ) + 2 * c i)]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at this
  have h1 := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset d)) => sq_nonneg ((m i : ℝ) + c i)
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset d)) => sq_nonneg (c i)
  nlinarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.weighted_conv
#print axioms PaperVerify.IM8.jap2_le_japc
