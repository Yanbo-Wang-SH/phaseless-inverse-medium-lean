import PaperVerify.IM8BnRank
import PaperVerify.IM8BnFekete
import PaperVerify.IM8SurfDens
import PaperVerify.IM8PatchFull

/-!
# lem:born-sample: finite sampling of Born data

Proof in the paper: take Fekete points for `V₁` (the complex span of `Ẇ_p`) and `V₂` (the real span of `Ṁ_p`) to
form one batch; choose `⌊m/b⌋` batches successively (each avoiding the points already chosen) and fill up the
rest; if the data have sum of squares `≤ 4mε²`, some batch contributes `≤ 8bε²`, and on that batch (eq:fekete)
and the approximation of lem:born-rank give `‖𝒜(v)‖_{L∞(U)} ≤ Cp³(ε + 2^{-p})`.

* `FekProp`, `batch_exists`: the Fekete property of a batch and its existence (the batch size is fixed to
  `2·#ι+1`, with extra points added where needed);
* `list_exists`: a list of `m` distinct points, and the pigeonhole argument;
* `Setup.surf_noAtoms`: `σ×σ` has no atoms (a consequence of `SurfDens`);
* **`Setup.born_sample`**.
-/

open MeasureTheory Metric Set Filter
open scoped Real Topology ENNReal

local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace PaperVerify.IM8

section Abstract
variable {X : Type*} {ι : Type*} [Fintype ι]

/-- Fekete property of a batch `β` at the point `x` (for the complex family `w1` and the real family `w2`
simultaneously). -/
def FekProp (w1 : ι → X → ℂ) (w2 : ι → X → ℝ) (β : Finset X) (x : X) : Prop :=
  (∀ a : ι → ℂ, ‖∑ i, a i * w1 i x‖ ≤ 2 * ∑ y ∈ β, ‖∑ i, a i * w1 i y‖) ∧
  (∀ a : ι → ℝ, ‖∑ i, a i * w2 i x‖ ≤ 2 * ∑ y ∈ β, ‖∑ i, a i * w2 i y‖)

theorem sum_fin_le [DecidableEq X] {β : Finset X} (f : X → ℝ) (hf : ∀ y, 0 ≤ f y) {d : ℕ} (z : Fin d → X)
    (hz : Function.Injective z) (hsub : Finset.univ.image z ⊆ β) :
    ∑ j, f (z j) ≤ ∑ y ∈ β, f y := by
  classical
  rw [← Finset.sum_image (fun x _ y _ h => hz h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hf y)

/-- One batch: `2·#ι+1` points avoiding a given finite set, with the Fekete property outside a finite set. -/
theorem batch_exists {U : Set X} (hU : U.Infinite) (w1 : ι → X → ℂ) (w2 : ι → X → ℝ)
    (hb1 : ∀ i, ∃ M, ∀ x ∈ U, ‖w1 i x‖ ≤ M) (hb2 : ∀ i, ∃ M, ∀ x ∈ U, ‖w2 i x‖ ≤ M)
    (F : Finset X) :
    ∃ β : Finset X, β.card = 2 * Fintype.card ι + 1 ∧ (↑β : Set X) ⊆ U \ ↑F ∧
      ∃ G : Finset X, ∀ x ∈ U \ ↑G, FekProp w1 w2 β x := by
  classical
  obtain ⟨d1, z1, hd1, hz1i, hz1T, hz1⟩ := fekete (U \ ↑F) w1
    (fun i => let ⟨M, hM⟩ := hb1 i; ⟨M, fun x hx => hM x hx.1⟩)
  set E1 : Finset X := Finset.univ.image z1 with hE1
  obtain ⟨d2, z2, hd2, hz2i, hz2T, hz2⟩ := fekete (U \ ↑(F ∪ E1)) w2
    (fun i => let ⟨M, hM⟩ := hb2 i; ⟨M, fun x hx => hM x hx.1⟩)
  set E2 : Finset X := Finset.univ.image z2 with hE2
  have hE1c : E1.card = d1 := by rw [hE1, Finset.card_image_of_injective _ hz1i, Finset.card_fin]
  have hE2c : E2.card = d2 := by rw [hE2, Finset.card_image_of_injective _ hz2i, Finset.card_fin]
  have m1 : ∀ x ∈ E1, x ∈ U ∧ x ∉ F := fun x hx => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hz1T j).1, fun h => (hz1T j).2 h⟩
  have m2 : ∀ x ∈ E2, x ∈ U ∧ x ∉ F ∧ x ∉ E1 := fun x hx => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    have h := hz2T j
    refine ⟨h.1, fun h' => h.2 ?_, fun h' => h.2 ?_⟩ <;> simp [h']
  have hinf : (U \ ↑(F ∪ E1 ∪ E2)).Infinite := hU.diff (Finset.finite_toSet _)
  obtain ⟨P, hPs, hPc⟩ := hinf.exists_subset_card_eq (2 * Fintype.card ι + 1 - d1 - d2)
  have mP : ∀ x ∈ P, x ∈ U ∧ x ∉ F ∧ x ∉ E1 ∧ x ∉ E2 := fun x hx => by
    have h := hPs hx
    refine ⟨h.1, fun h' => h.2 ?_, fun h' => h.2 ?_, fun h' => h.2 ?_⟩ <;> simp [h']
  have hdis12 : Disjoint E1 E2 := Finset.disjoint_left.mpr fun x h1 h2 => (m2 x h2).2.2 h1
  have hdis3 : Disjoint (E1 ∪ E2) P := Finset.disjoint_left.mpr fun x h12 hP => by
    rcases Finset.mem_union.mp h12 with h | h
    · exact (mP x hP).2.2.1 h
    · exact (mP x hP).2.2.2 h
  refine ⟨E1 ∪ E2 ∪ P, ?_, ?_, F ∪ E1, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis3, Finset.card_union_of_disjoint hdis12, hE1c, hE2c, hPc]
    omega
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact ⟨(m1 x h).1, (m1 x h).2⟩
      · exact ⟨(m2 x h).1, (m2 x h).2.1⟩
    · exact ⟨(mP x h).1, (mP x h).2.1⟩
  · intro x hx
    have hxF : x ∈ U \ ↑F := ⟨hx.1, fun h => hx.2 (by simp [h])⟩
    have hs1 : Finset.univ.image z1 ⊆ E1 ∪ E2 ∪ P := fun y hy => by simp [hE1, hy]
    have hs2 : Finset.univ.image z2 ⊆ E1 ∪ E2 ∪ P := fun y hy => by simp [hE2, hy]
    refine ⟨fun a => (hz1 a x hxF).trans ?_, fun a => (hz2 a x hx).trans ?_⟩
    · exact mul_le_mul_of_nonneg_left
        (sum_fin_le (fun y => ‖∑ i, a i * w1 i y‖) (fun _ => norm_nonneg _) z1 hz1i hs1) (by norm_num)
    · exact mul_le_mul_of_nonneg_left
        (sum_fin_le (fun y => ‖∑ i, a i * w2 i y‖) (fun _ => norm_nonneg _) z2 hz2i hs2) (by norm_num)

/-- A list of `m` distinct points: for every nonnegative `h`, some batch `β ⊆ Z` satisfies
`m·Σ_β h ≤ 2b·Σ_Z h`. -/
theorem list_exists {U : Set X} (hU : U.Infinite) (w1 : ι → X → ℂ) (w2 : ι → X → ℝ)
    (hb1 : ∀ i, ∃ M, ∀ x ∈ U, ‖w1 i x‖ ≤ M) (hb2 : ∀ i, ∃ M, ∀ x ∈ U, ‖w2 i x‖ ≤ M)
    {m : ℕ} (hm : 2 * Fintype.card ι + 1 ≤ m) :
    ∃ Z : Finset X, Z.card = m ∧ (↑Z : Set X) ⊆ U ∧ ∃ G : Finset X, ∀ h : X → ℝ, (∀ y, 0 ≤ h y) →
      ∃ β ⊆ Z, β.card = 2 * Fintype.card ι + 1 ∧
        (m : ℝ) * ∑ y ∈ β, h y ≤ 2 * (2 * Fintype.card ι + 1) * ∑ y ∈ Z, h y ∧
        ∀ x ∈ U \ ↑G, FekProp w1 w2 β x := by
  classical
  set B := 2 * Fintype.card ι + 1 with hB
  choose f hfc hfs g hg using batch_exists hU w1 w2 hb1 hb2
  let Fs : ℕ → Finset X := fun n => Nat.rec (motive := fun _ => Finset X) ∅ (fun _ A => A ∪ f A) n
  have hFsS : ∀ n, Fs (n + 1) = Fs n ∪ f (Fs n) := fun n => rfl
  have hFs0 : Fs 0 = ∅ := rfl
  have hdisj : ∀ n, Disjoint (Fs n) (f (Fs n)) := fun n =>
    Finset.disjoint_right.mpr fun x hx h => (hfs (Fs n) hx).2 h
  have hFsU : ∀ n, (↑(Fs n) : Set X) ⊆ U := by
    intro n; induction n with
    | zero => simp [hFs0]
    | succ n ih =>
      rw [hFsS, Finset.coe_union]
      exact union_subset ih fun x hx => (hfs (Fs n) hx).1
  have hmono : ∀ n k, n ≤ k → Fs n ⊆ Fs k := by
    intro n k hnk
    induction k, hnk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (by rw [hFsS]; exact Finset.subset_union_left)
  have hcard : ∀ n, (Fs n).card = n * B := by
    intro n; induction n with
    | zero => simp [hFs0]
    | succ n ih => rw [hFsS, Finset.card_union_of_disjoint (hdisj n), ih, hfc]; ring
  have hsum : ∀ (h : X → ℝ) n, ∑ y ∈ Fs n, h y = ∑ k ∈ Finset.range n, ∑ y ∈ f (Fs k), h y := by
    intro h n; induction n with
    | zero => simp [hFs0]
    | succ n ih => rw [hFsS, Finset.sum_union (hdisj n), ih, Finset.sum_range_succ]
  set nb := m / B with hnbd
  have hB0 : 0 < B := by omega
  have hnb : 1 ≤ nb := (Nat.le_div_iff_mul_le hB0).mpr (by omega)
  have hnbB : nb * B ≤ m := Nat.div_mul_le_self m B
  have hlt : m < B * (nb + 1) := Nat.lt_mul_div_succ m hB0
  have hBnb : B ≤ B * nb := Nat.le_mul_of_pos_right B hnb
  have hm2 : m ≤ 2 * (B * nb) := by rw [Nat.mul_succ] at hlt; omega
  have hinf : (U \ ↑(Fs nb)).Infinite := hU.diff (Finset.finite_toSet _)
  obtain ⟨P, hPs, hPc⟩ := hinf.exists_subset_card_eq (m - nb * B)
  have hdP : Disjoint (Fs nb) P := Finset.disjoint_right.mpr fun x hx h => (hPs hx).2 h
  refine ⟨Fs nb ∪ P, ?_, ?_, (Finset.range nb).biUnion fun k => g (Fs k), fun h h0 => ?_⟩
  · rw [Finset.card_union_of_disjoint hdP, hcard, hPc]; omega
  · rw [Finset.coe_union]; exact union_subset (hFsU nb) fun x hx => (hPs hx).1
  obtain ⟨n, hn, hmin⟩ := Finset.exists_min_image (Finset.range nb) (fun k => ∑ y ∈ f (Fs k), h y)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hn' : n + 1 ≤ nb := Finset.mem_range.mp hn
  refine ⟨f (Fs n), ?_, hfc _, ?_, fun x hx => hg (Fs n) x ⟨hx.1, fun h' => hx.2 ?_⟩⟩
  · have h1 : f (Fs n) ⊆ Fs (n + 1) := by rw [hFsS]; exact Finset.subset_union_right
    exact (h1.trans (hmono (n + 1) nb hn')).trans Finset.subset_union_left
  · have hS0 : 0 ≤ ∑ y ∈ f (Fs n), h y := Finset.sum_nonneg fun y _ => h0 y
    have h1 : (nb : ℝ) * ∑ y ∈ f (Fs n), h y ≤ ∑ y ∈ Fs nb, h y := by
      rw [hsum]
      have := Finset.card_nsmul_le_sum (Finset.range nb) (fun k => ∑ y ∈ f (Fs k), h y) _ hmin
      simpa [nsmul_eq_mul] using this
    have h2 : ∑ y ∈ Fs nb, h y ≤ ∑ y ∈ Fs nb ∪ P, h y :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun y _ _ => h0 y
    have h3 : (m : ℝ) ≤ 2 * B * nb := by
      have : (m : ℝ) ≤ ((2 * (B * nb) : ℕ) : ℝ) := by exact_mod_cast hm2
      push_cast at this; linarith
    have hB' : ((B : ℕ) : ℝ) = 2 * (Fintype.card ι : ℝ) + 1 := by rw [hB]; push_cast; ring
    rw [← hB']
    calc (m : ℝ) * ∑ y ∈ f (Fs n), h y ≤ 2 * B * nb * ∑ y ∈ f (Fs n), h y :=
          mul_le_mul_of_nonneg_right h3 hS0
      _ = 2 * B * (nb * ∑ y ∈ f (Fs n), h y) := by ring
      _ ≤ 2 * B * ∑ y ∈ Fs nb ∪ P, h y := by
          apply mul_le_mul_of_nonneg_left (h1.trans h2); positivity
  · exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨n, hn, h'⟩)

/-- Numerical estimate on a batch: `Σ_β b ≤ 3Bε + B e`. -/
theorem batch_est {β : Finset X} {B : ℕ} (hc : β.card = B) (a b : X → ℝ) {e ε : ℝ}
    (hε : 0 ≤ ε) (ha0 : ∀ y, 0 ≤ a y) (hab : ∀ y ∈ β, b y ≤ a y + e)
    (hsq : ∑ y ∈ β, a y ^ 2 ≤ 8 * B * ε ^ 2) :
    ∑ y ∈ β, b y ≤ 3 * B * ε + B * e := by
  have h1 : ∑ y ∈ β, b y ≤ ∑ y ∈ β, a y + B * e := by
    calc ∑ y ∈ β, b y ≤ ∑ y ∈ β, (a y + e) := Finset.sum_le_sum hab
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, hc, nsmul_eq_mul]
  have h2 : (∑ y ∈ β, a y) ^ 2 ≤ (3 * B * ε) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := β) (f := a)
    rw [hc] at this
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    calc _ ≤ (B : ℝ) * ∑ y ∈ β, a y ^ 2 := this
      _ ≤ B * (8 * B * ε ^ 2) := mul_le_mul_of_nonneg_left hsq hB0
      _ ≤ (3 * B * ε) ^ 2 := by nlinarith [sq_nonneg ((B : ℝ) * ε)]
  have h3 : ∑ y ∈ β, a y ≤ 3 * B * ε := by
    have hs0 : 0 ≤ ∑ y ∈ β, a y := Finset.sum_nonneg fun y _ => ha0 y
    have ht0 : 0 ≤ 3 * (B : ℝ) * ε := by positivity
    nlinarith
  linarith

end Abstract

namespace Setup
variable (S : Setup) {σ : Measure S.Γ}

/-- The product of `SurfDens` measures has no atoms. -/
theorem surf_noAtoms (hσ : SurfDens σ) : NullSingletonClass (σ.prod σ) := by
  haveI : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  have h1 : ∀ a : S.Γ, σ {a} = 0 := by
    intro a
    obtain ⟨c⟩ := S.hΓ.chart a a.2
    obtain ⟨r', hr', -, C, -, hd⟩ := hσ a a.2 c
    have := hd {0} (singleton_subset_iff.mpr (mem_ball_self hr')) (measurableSet_singleton 0)
    rw [image_singleton, c.phiS_zero a.2, measure_singleton (μ := (volume : Measure (Fin 2 → ℝ))), mul_zero] at this
    exact le_antisymm this zero_le
  refine ⟨fun x => ?_⟩
  obtain ⟨a, b⟩ := x
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, h1, zero_mul]

theorem norm_eexp (x y : R3) : ‖Complex.exp (-(Complex.I * S.k * (‖x - y‖ : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- **lem:born-sample**. The data condition `‖𝒜_Z(v)‖_m ≤ 2ε` is written as `Σ_j |𝒜(v)(z_j)|² ≤ 4mε²`;
the `L∞(U)` bound is stated almost everywhere for `σ×σ` restricted to `U`; the `2^{-p}` term carries the factor
`∫_{K_*}|v|` (bounded for `v ∈ 𝒦 − 𝒦`). The same list serves both `Ẇ` and `Ṁ`. -/
theorem born_sample (hσ : SurfDens σ) : ∃ C2 Cs : ℝ, 0 ≤ C2 ∧ 0 ≤ Cs ∧ ∀ p : ℕ, 1 ≤ p →
    ∀ m : ℕ, C2 * (p : ℝ) ^ 3 ≤ m → ∀ U : Set (S.Γ × S.Γ), MeasurableSet U → 0 < (σ.prod σ) U →
    ∃ z : Fin m → S.Γ × S.Γ, Function.Injective z ∧ (∀ j, z j ∈ U) ∧
      ∀ v : R3 → ℝ, Integrable v S.μK → ∀ ε : ℝ, 0 ≤ ε →
        (∑ j, ‖S.bW v (z j).1 (z j).2‖ ^ 2 ≤ 4 * m * ε ^ 2 →
          ∀ᵐ x ∂(σ.prod σ).restrict U,
            ‖S.bW v x.1 x.2‖ ≤ Cs * (p : ℝ) ^ 3 * (ε + (1 / 2) ^ p * ∫ z, |v z| ∂S.μK)) ∧
        (∑ j, (S.bM v (z j).1 (z j).2) ^ 2 ≤ 4 * m * ε ^ 2 →
          ∀ᵐ x ∂(σ.prod σ).restrict U,
            |S.bM v x.1 x.2| ≤ Cs * (p : ℝ) ^ 3 * (ε + (1 / 2) ^ p * ∫ z, |v z| ∂S.μK)) := by
  classical
  haveI : CompactSpace S.Γ := isCompact_iff_compactSpace.mp S.hΓ.compact
  haveI : IsFiniteMeasure σ := dens_finite S.hΓ hσ
  haveI := S.surf_noAtoms hσ
  obtain ⟨C0, C, hC0, hC, HR⟩ := S.born_rank
  refine ⟨2 * C0 + 1, 6 * (2 * C0 + 1) * (1 + C), by positivity, by positivity,
    fun p hp m hm U hU hUpos => ?_⟩
  obtain ⟨ι, hι, Pp, w, hcard, -, -, hwc, happ⟩ := HR p hp
  set E : S.Γ × S.Γ → ℂ := fun x => Complex.exp (-(Complex.I * S.k * (‖(x.1 : R3) - x.2‖ : ℂ))) with hEd
  have hE1 : ∀ x, ‖E x‖ = 1 := fun x => S.norm_eexp _ _
  let w1 : ι → S.Γ × S.Γ → ℂ := fun i x => w i x.1 x.2
  let w2 : ι → S.Γ × S.Γ → ℝ := fun i x => (E x * w1 i x).re
  have hw1c : ∀ i, Continuous (w1 i) := fun i =>
    (hwc i).comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) fun x => mk_mem_prod x.1.2 x.2.2
  have hb1 : ∀ i, ∃ M, ∀ x ∈ U, ‖w1 i x‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hw1c i).continuousOn
    exact ⟨M, fun x _ => hM x (mem_univ x)⟩
  have hb2 : ∀ i, ∃ M, ∀ x ∈ U, ‖w2 i x‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := hb1 i
    refine ⟨M, fun x hx => ?_⟩
    calc ‖w2 i x‖ = |(E x * w1 i x).re| := Real.norm_eq_abs _
      _ ≤ ‖E x * w1 i x‖ := Complex.abs_re_le_norm _
      _ = ‖w1 i x‖ := by rw [norm_mul, hE1, one_mul]
      _ ≤ M := hM x hx
  have hUinf : U.Infinite := fun hfin => (hUpos.ne' (hfin.measure_zero _))
  set B := 2 * Fintype.card ι + 1 with hBd
  have hP3 : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hp)
  have hBle : (B : ℝ) ≤ (2 * C0 + 1) * (p : ℝ) ^ 3 := by
    rw [hBd]; push_cast; nlinarith
  have hmB : B ≤ m := by
    have : (B : ℝ) ≤ m := hBle.trans hm
    exact_mod_cast this
  obtain ⟨Z, hZc, hZU, G, hZ⟩ := list_exists hUinf w1 w2 hb1 hb2 hmB
  let eZ : Fin m ≃ Z := (Finset.equivFinOfCardEq hZc).symm
  let z : Fin m → S.Γ × S.Γ := fun j => (eZ j : S.Γ × S.Γ)
  have hzi : Function.Injective z := fun j k h => eZ.injective (Subtype.ext h)
  have hsumZ : ∀ f : S.Γ × S.Γ → ℝ, ∑ j, f (z j) = ∑ y ∈ Z, f y := fun f => by
    rw [← Finset.sum_coe_sort Z]
    exact Fintype.sum_equiv eZ _ _ fun j => rfl
  have hGnull : ∀ᵐ x ∂(σ.prod σ).restrict U, x ∉ (↑G : Set (S.Γ × S.Γ)) := by
    apply ae_restrict_of_ae
    exact measure_eq_zero_iff_ae_notMem.mp (G.finite_toSet.measure_zero _)
  have hUae : ∀ᵐ x ∂(σ.prod σ).restrict U, x ∈ U := ae_restrict_mem hU
  refine ⟨z, hzi, fun j => hZU (eZ j).2, fun v hv ε hε => ?_⟩
  set I := ∫ z, |v z| ∂S.μK with hId
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  set e := C * (1 / 2) ^ p * I with hed
  have he0 : 0 ≤ e := by positivity
  set g1 : S.Γ × S.Γ → ℂ := fun x => ∑ i, (Pp v i : ℂ) * w1 i x
  have happ1 : ∀ x : S.Γ × S.Γ, ‖S.bW v x.1 x.2 - g1 x‖ ≤ e := fun x =>
    happ v hv x.1 x.1.2 x.2 x.2.2
  have happ2 : ∀ x : S.Γ × S.Γ, ‖S.bM v x.1 x.2 - ∑ i, Pp v i * w2 i x‖ ≤ e := fun x => by
    have hid : S.bM v x.1 x.2 - ∑ i, Pp v i * w2 i x = (E x * (S.bW v x.1 x.2 - g1 x)).re := by
      simp only [Setup.bM, w2, g1, mul_sub, Complex.sub_re, Finset.mul_sum, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, Complex.re_ofReal_mul]
    rw [hid]
    calc ‖(E x * (S.bW v x.1 x.2 - g1 x)).re‖ = |(E x * (S.bW v x.1 x.2 - g1 x)).re| := Real.norm_eq_abs _
      _ ≤ ‖E x * (S.bW v x.1 x.2 - g1 x)‖ := Complex.abs_re_le_norm _
      _ = ‖S.bW v x.1 x.2 - g1 x‖ := by rw [norm_mul, hE1, one_mul]
      _ ≤ e := happ1 x
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  -- final numerical step
  have hfin : ∀ (A : S.Γ × S.Γ → ℝ) (gg : S.Γ × S.Γ → ℝ) (β : Finset (S.Γ × S.Γ)),
      β.card = B → (∀ y, 0 ≤ A y) → (∀ y, A y ≤ gg y + e) → (∀ y, gg y ≤ A y + e) →
      (m : ℝ) * ∑ y ∈ β, A y ^ 2 ≤ 2 * (2 * Fintype.card ι + 1) * ∑ y ∈ Z, A y ^ 2 →
      ∑ y ∈ Z, A y ^ 2 ≤ 4 * m * ε ^ 2 →
      ∀ x, gg x ≤ 2 * ∑ y ∈ β, gg y → A x ≤ 6 * (2 * C0 + 1) * (1 + C) * (p : ℝ) ^ 3 * (ε + (1 / 2) ^ p * I) := by
    intro A gg β hβc hA0 hAg hgA hpig hdat x hx
    have hB' : (2 * (Fintype.card ι : ℝ) + 1) = B := by rw [hBd]; push_cast; ring
    have hsq : ∑ y ∈ β, A y ^ 2 ≤ 8 * B * ε ^ 2 := by
      rw [hB'] at hpig
      have h1 : (m : ℝ) * ∑ y ∈ β, A y ^ 2 ≤ m * (8 * B * ε ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hdat (by positivity : (0:ℝ) ≤ 2 * B)]
      exact le_of_mul_le_mul_left h1 hm0
    have hb := batch_est hβc A gg hε hA0 (fun y _ => hgA y) hsq
    have hX : 0 ≤ (1 / 2 : ℝ) ^ p * I := by positivity
    have h1 : (B : ℝ) * ε ≤ (2 * C0 + 1) * (p : ℝ) ^ 3 * ε := mul_le_mul_of_nonneg_right hBle hε
    have h2 : (B : ℝ) * (C * ((1 / 2) ^ p * I)) ≤ (2 * C0 + 1) * (p : ℝ) ^ 3 * (C * ((1 / 2) ^ p * I)) :=
      mul_le_mul_of_nonneg_right hBle (by positivity)
    have hB1 : (1 : ℝ) ≤ B := by rw [← hB']; have := (Nat.cast_nonneg (Fintype.card ι) : (0:ℝ) ≤ _); linarith
    have hCX : 0 ≤ C * ((1 / 2) ^ p * I) := by positivity
    have hK : 0 ≤ (2 * C0 + 1) * (p : ℝ) ^ 3 := by positivity
    have he' : e = C * ((1 / 2) ^ p * I) := by rw [hed]; ring
    rw [he'] at hb hAg
    have := hAg x
    nlinarith [mul_nonneg hK hε, mul_nonneg (mul_nonneg hK hε) hC, mul_nonneg hK hX,
      mul_nonneg hK hCX, mul_le_mul_of_nonneg_right hB1 hCX]
  constructor
  · intro hdat
    obtain ⟨β, -, hβc, hpig, hβF⟩ := hZ (fun y => ‖S.bW v y.1 y.2‖ ^ 2) (fun _ => by positivity)
    filter_upwards [hGnull, hUae] with x hxG hxU
    refine hfin (fun y => ‖S.bW v y.1 y.2‖) (fun y => ‖g1 y‖) β hβc (fun _ => norm_nonneg _)
      (fun y => ?_) (fun y => ?_) hpig
      (by show ∑ y ∈ Z, ‖S.bW v y.1 y.2‖ ^ 2 ≤ _
          have := hsumZ (fun y => ‖S.bW v y.1 y.2‖ ^ 2); linarith) x
      ((hβF x ⟨hxU, hxG⟩).1 fun i => (Pp v i : ℂ))
    · have := happ1 y
      have := norm_sub_norm_le (S.bW v y.1 y.2) (g1 y); linarith
    · have := happ1 y
      have := norm_sub_norm_le (g1 y) (S.bW v y.1 y.2); rw [norm_sub_rev] at this; linarith
  · intro hdat
    obtain ⟨β, -, hβc, hpig, hβF⟩ := hZ (fun y => |S.bM v y.1 y.2| ^ 2) (fun _ => by positivity)
    filter_upwards [hGnull, hUae] with x hxG hxU
    refine hfin (fun y => |S.bM v y.1 y.2|) (fun y => ‖∑ i, Pp v i * w2 i y‖) β hβc (fun _ => abs_nonneg _)
      (fun y => ?_) (fun y => ?_) hpig
      (by show ∑ y ∈ Z, |S.bM v y.1 y.2| ^ 2 ≤ _
          have := hsumZ (fun y => |S.bM v y.1 y.2| ^ 2); simp only [sq_abs] at this ⊢; linarith) x
      ((hβF x ⟨hxU, hxG⟩).2 fun i => Pp v i)
    · have := happ2 y
      have := norm_sub_norm_le (S.bM v y.1 y.2) (∑ i, Pp v i * w2 i y)
      rw [Real.norm_eq_abs] at this; linarith
    · have := happ2 y
      have := norm_sub_norm_le (∑ i, Pp v i * w2 i y) (S.bM v y.1 y.2)
      rw [norm_sub_rev, Real.norm_eq_abs (S.bM v y.1 y.2)] at this; linarith

end Setup
end PaperVerify.IM8

#print axioms PaperVerify.IM8.Setup.born_sample
