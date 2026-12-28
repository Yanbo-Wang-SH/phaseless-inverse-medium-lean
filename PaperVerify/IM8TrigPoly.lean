import PaperVerify.IM8BernWalsh

/-!
# The class `TP l` of trigonometric functions of degree `l`, and polynomials in angular coordinates

`TP l g`: there is a polynomial `p` with `deg p ≤ 2l` and `p(e^{iθ}) = e^{ilθ}g(θ)` (for all complex `θ`).
* Closure properties: `TP_const`, `TP_cos`, `TP_sin`, `TP_mono`, `TP_add`, `TP_smul`, `TP_mul`, `TP_pow`,
  `TP_prod`, `TP_sum`;
* `TP_eval`: substituting three `TP 1` functions into `P` of total degree `≤ l` gives an element of `TP l`;
* `xyz α β = (cos β cos α, cos β sin α, sin β)` (angular coordinates of the unit sphere, that is, the direction part
  of `IM8AngChart.ang`);
* **`chart_poly_bound`**: `P` of total degree `≤ l` satisfies
  `|P(xyz(α,β))| ≤ sup_{real}|P∘xyz| · e^{l|Im α|} · e^{l|Im β|}`.
  With `P` the homogeneous polynomial of `r^lY_{lm}` this is the angular bound for regular waves in steerlem, Step 3
  (without the factor `(2l+1)²` of the bound `(2l+1)²·sup·e^{2lδ}` in the paper).
-/

open Complex Polynomial

namespace PaperVerify.IM8

def TP (l : ℕ) (g : ℂ → ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ 2 * l ∧ ∀ θ : ℂ, p.eval (exp (I * θ)) = exp (I * l * θ) * g θ

theorem TP_congr {l : ℕ} {g h : ℂ → ℂ} (hgh : ∀ θ, g θ = h θ) (hg : TP l g) : TP l h := by
  obtain ⟨p, hp, hpg⟩ := hg
  exact ⟨p, hp, fun θ => by rw [hpg, hgh]⟩

theorem exp_pow_I (θ : ℂ) (k : ℕ) : exp (I * θ) ^ k = exp (I * k * θ) := by
  rw [← Complex.exp_nat_mul]; ring_nf

theorem TP_const (c : ℂ) : TP 0 (fun _ => c) :=
  ⟨C c, by simp, fun θ => by simp⟩

theorem TP_cos : TP 1 Complex.cos := by
  refine ⟨C (1 / 2) * (X ^ 2 + 1), by compute_degree!, fun θ => ?_⟩
  set e := exp (I * θ)
  have h0 : exp (θ * I) - e = 0 := by rw [mul_comm]; ring
  have h1 : e * exp (-θ * I) - 1 = 0 := by rw [← exp_add]; ring_nf; simp
  simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one, Nat.cast_one, mul_one]
  rw [Complex.cos]
  linear_combination (-(e / 2)) * h0 + (-1 / 2) * h1

theorem TP_sin : TP 1 Complex.sin := by
  refine ⟨C (I / 2) * (1 - X ^ 2), by compute_degree!, fun θ => ?_⟩
  set e := exp (I * θ)
  have h0 : exp (θ * I) - e = 0 := by rw [mul_comm]; ring
  have h1 : e * exp (-θ * I) - 1 = 0 := by rw [← exp_add]; ring_nf; simp
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one, Nat.cast_one, mul_one]
  rw [Complex.sin]
  linear_combination (I * e / 2) * h0 + (-I / 2) * h1

theorem TP_mono {l m : ℕ} (hlm : l ≤ m) {g : ℂ → ℂ} (hg : TP l g) : TP m g := by
  obtain ⟨p, hp, hpg⟩ := hg
  refine ⟨p * X ^ (m - l), ?_, fun θ => ?_⟩
  · calc (p * X ^ (m - l)).natDegree ≤ p.natDegree + (X ^ (m - l) : ℂ[X]).natDegree :=
          natDegree_mul_le
      _ ≤ 2 * l + (m - l) := add_le_add hp (natDegree_X_pow_le _)
      _ ≤ 2 * m := by omega
  · rw [eval_mul, eval_pow, eval_X, hpg, exp_pow_I, mul_comm (exp _) (g θ), mul_assoc, ← exp_add]
    rw [mul_comm (g θ)]; congr 2
    rw [Nat.cast_sub hlm]; ring

theorem TP_add {l : ℕ} {g h : ℂ → ℂ} (hg : TP l g) (hh : TP l h) : TP l (fun θ => g θ + h θ) := by
  obtain ⟨p, hp, hpg⟩ := hg
  obtain ⟨q, hq, hqh⟩ := hh
  exact ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), fun θ => by
    rw [eval_add, hpg, hqh]; ring⟩

theorem TP_smul {l : ℕ} (c : ℂ) {g : ℂ → ℂ} (hg : TP l g) : TP l (fun θ => c * g θ) := by
  obtain ⟨p, hp, hpg⟩ := hg
  exact ⟨C c * p, (natDegree_C_mul_le _ _).trans hp, fun θ => by
    rw [eval_mul, eval_C, hpg]; ring⟩

theorem TP_mul {l m : ℕ} {g h : ℂ → ℂ} (hg : TP l g) (hh : TP m h) :
    TP (l + m) (fun θ => g θ * h θ) := by
  obtain ⟨p, hp, hpg⟩ := hg
  obtain ⟨q, hq, hqh⟩ := hh
  refine ⟨p * q, natDegree_mul_le.trans (by omega), fun θ => ?_⟩
  rw [eval_mul, hpg, hqh]
  have : exp (I * ((l + m : ℕ) : ℂ) * θ) = exp (I * l * θ) * exp (I * m * θ) := by
    rw [← exp_add]; push_cast; ring_nf
  rw [this]; ring

theorem TP_pow {l : ℕ} {g : ℂ → ℂ} (hg : TP l g) (k : ℕ) : TP (l * k) (fun θ => g θ ^ k) := by
  induction k with
  | zero => simpa using TP_const 1
  | succ k ih =>
    have := TP_mul ih hg
    rw [show l * (k + 1) = l * k + l by ring]
    exact TP_congr (fun θ => by ring) this

theorem TP_prod {ι : Type*} (s : Finset ι) (k : ι → ℕ) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, TP (k i) (f i)) : TP (∑ i ∈ s, k i) (fun θ => ∏ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TP_const 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact TP_congr (fun θ => by rw [Finset.prod_insert ha]) (TP_mul h1 h2)

theorem TP_sum {ι : Type*} (s : Finset ι) {l : ℕ} (f : ι → ℂ → ℂ) (h : ∀ i ∈ s, TP l (f i)) :
    TP l (fun θ => ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact TP_mono (Nat.zero_le l) (by simpa using TP_const 0)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact TP_congr (fun θ => by rw [Finset.sum_insert ha]) (TP_add h1 h2)

theorem TP_eval {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ) {l : ℕ} (hP : P.totalDegree ≤ l)
    (c : σ → ℂ → ℂ) (hc : ∀ i, TP 1 (c i)) :
    TP l (fun θ => MvPolynomial.eval (fun i => c i θ) P) := by
  refine TP_congr (fun θ => (MvPolynomial.eval_eq' (fun i => c i θ) P).symm) ?_
  refine TP_sum _ _ fun d hd => ?_
  have hdeg : ∑ i, d i ≤ l := by
    have := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype d (fun _ e => e) (by simp)] at this
    exact this.trans hP
  have hprod := TP_prod Finset.univ (fun i => 1 * d i) (fun i θ => c i θ ^ d i)
    (fun i _ => TP_pow (hc i) (d i))
  simp only [one_mul] at hprod
  exact TP_smul _ (TP_mono hdeg hprod)

/-- Angular coordinates of the unit sphere (direction part). -/
noncomputable def xyz (α β : ℂ) : Fin 3 → ℂ :=
  ![Complex.cos β * Complex.cos α, Complex.cos β * Complex.sin α, Complex.sin β]

theorem TP_xyz_alpha (β : ℂ) (i : Fin 3) : TP 1 (fun α => xyz α β i) := by
  fin_cases i
  · exact TP_smul _ TP_cos
  · exact TP_smul _ TP_sin
  · exact TP_mono (Nat.zero_le 1) (TP_const _)

theorem TP_xyz_beta (α : ℂ) (i : Fin 3) : TP 1 (fun β => xyz α β i) := by
  fin_cases i
  · exact TP_congr (fun β => by simp [xyz, mul_comm]) (TP_smul (Complex.cos α) TP_cos)
  · exact TP_congr (fun β => by simp [xyz, mul_comm]) (TP_smul (Complex.sin α) TP_cos)
  · exact TP_congr (fun β => by simp [xyz]) TP_sin

theorem trig_bound' {l : ℕ} {g : ℂ → ℂ} (hg : TP l g) {S : ℝ} (hS : ∀ x : ℝ, ‖g x‖ ≤ S) (θ : ℂ) :
    ‖g θ‖ ≤ S * Real.exp (l * |θ.im|) := by
  obtain ⟨p, hp, hpg⟩ := hg
  exact trig_bound hp hpg hS θ

/-- **Bound for polynomials at complex angular coordinates**. -/
theorem chart_poly_bound (P : MvPolynomial (Fin 3) ℂ) {l : ℕ} (hP : P.totalDegree ≤ l) {S : ℝ}
    (hS : ∀ x y : ℝ, ‖MvPolynomial.eval (xyz x y) P‖ ≤ S) (α β : ℂ) :
    ‖MvPolynomial.eval (xyz α β) P‖ ≤ S * Real.exp (l * |α.im|) * Real.exp (l * |β.im|) := by
  -- first step: real β, complex α
  have step1 : ∀ y : ℝ, ∀ α : ℂ, ‖MvPolynomial.eval (xyz α y) P‖ ≤ S * Real.exp (l * |α.im|) := by
    intro y α
    have hT := TP_eval P hP (fun i α => xyz α y i) (fun i => TP_xyz_alpha y i)
    exact trig_bound' hT (fun x => hS x y) α
  -- second step: fixed complex α, variable β
  have hT := TP_eval P hP (fun i β => xyz α β i) (fun i => TP_xyz_beta α i)
  exact trig_bound' hT (fun y => step1 y α) β

end PaperVerify.IM8

#print axioms PaperVerify.IM8.TP_eval
#print axioms PaperVerify.IM8.chart_poly_bound
