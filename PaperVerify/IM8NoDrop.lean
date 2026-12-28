import Mathlib

/-!
# Last part of lem:cyl: integration in time excludes a first drop to `V_*(t)/2`

`f(t) = 𝒱(t, v, x, 0)` (`v, x` fixed), `V(t) = V_*(t)`, `V ≤ B` on `[0,1]`.
* **`no_drop`**: `f` is continuous on `[0,1]`; whenever `f ≥ B/2` everywhere on `[s,t] ⊆ [0,1]`, we have
  `f(t) ≥ f(s) − αA(t − s)` (from the derivative bound `|f′| ≤ α_nV_* ≤ αA` and the mean value theorem);
  `f(0) − αA > B/2`.
  Then for all `t ∈ [0,1]`: `f(t) ≥ f(0) − αAt > B/2 ≥ V(t)/2`.
  In the paper `f(0) ≥ 0.9V_*(0)`, `V_* ≤ e^{α_n}V_*(0)`, `α_n = o(1)`, so the conditions hold.
-/

open Set Filter Topology

namespace PaperVerify.IM8

theorem no_drop {f V : ℝ → ℝ} {α A B : ℝ} (hαA : 0 ≤ α * A)
    (hf : ContinuousOn f (Icc 0 1)) (hV : ∀ t ∈ Icc (0 : ℝ) 1, V t ≤ B)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → (∀ u ∈ Icc s t, B / 2 ≤ f u) →
      f s - α * A * (t - s) ≤ f t)
    (h0 : B / 2 < f 0 - α * A) :
    ∀ t ∈ Icc (0 : ℝ) 1, f 0 - α * A * t ≤ f t ∧ V t / 2 < f t := by
  set S := {t : ℝ | f 0 - α * A * t ≤ f t} with hS
  have hsub : Icc (0 : ℝ) 1 ⊆ S := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · have hg : ContinuousOn (fun t => f t - (f 0 - α * A * t)) (Icc 0 1) :=
        hf.sub (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      have hcl := hg.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0:ℝ)))
      have e : S ∩ Icc 0 1 = Icc 0 1 ∩ (fun t => f t - (f 0 - α * A * t)) ⁻¹' Ici 0 := by
        ext t; simp only [hS, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ici, sub_nonneg]
        tauto
      rw [e]; exact hcl
    · simp [hS]
    · intro x ⟨hxS, hx0, hx1⟩
      have hxS' : f 0 - α * A * x ≤ f x := hxS
      have hfx : B / 2 < f x := by nlinarith
      -- continuity: f > B/2 just to the right of x
      have hcont : ContinuousWithinAt f (Icc 0 1) x := hf x ⟨hx0, hx1.le⟩
      have hev : ∀ᶠ u in 𝓝[Icc 0 1] x, B / 2 < f u := hcont (lt_mem_nhds hfx)
      have hev' : ∀ᶠ u in 𝓝[>] x, B / 2 < f u ∧ u ≤ 1 := by
        have h1 : 𝓝[>] x ≤ 𝓝[Icc 0 1] x := by
          apply nhdsWithin_le_of_mem
          exact mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, hx1, fun u ⟨hu1, hu2⟩ =>
            ⟨by simp at hu2; linarith, le_of_lt hu1⟩⟩
        have h2 : ∀ᶠ u in 𝓝[>] x, u < 1 :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx1)
        filter_upwards [h1 hev, h2] with u hu hu1 using ⟨hu, hu1.le⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
        (eventually_nhdsWithin_iff.mp hev')
      have hball' : ∀ u, x < u → u < x + ε → B / 2 < f u ∧ u ≤ 1 := fun u hxu hu =>
        hball u (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith) hxu
      apply mem_nhdsWithin.mpr
      refine ⟨Iio (x + ε), isOpen_Iio, by simp; exact hε, fun y ⟨hy1, hy2⟩ => ?_⟩
      simp only [mem_Iio] at hy1; simp only [mem_Ioi] at hy2
      have hall : ∀ u ∈ Icc x y, B / 2 ≤ f u := by
        intro u ⟨hu1, hu2⟩
        rcases hu1.eq_or_lt with h | h
        · rw [← h]; exact hfx.le
        · exact (hball' u h (by linarith)).1.le
      have hy1' : y ≤ 1 := (hball' y hy2 hy1).2
      have := hlip x y hx0 hy2.le hy1' hall
      show f 0 - α * A * y ≤ f y
      nlinarith
  intro t ht
  have h1 : f 0 - α * A * t ≤ f t := hsub ht
  refine ⟨h1, ?_⟩
  have h2 : α * A * t ≤ α * A := by nlinarith [ht.2]
  have h3 := hV t ht
  linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.no_drop
