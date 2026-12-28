import Mathlib

/-!
# lem:comp: `K̇_c = (I+DV)^{−1}Ḋ(I+VD)^{−1}` and `(I+VD)^{−1} = I − VK_c`

In a ring `R`, `K(D) = DU`, where `U` is the two-sided inverse of `1+VD` and `W` the two-sided inverse of `1+DV`.
* `push_through`: `WD = DU`;
* **`Kc_increment`**: `K(D′) − K(D) = W′(D′−D)U`, i.e. `(I+D′V)^{−1}(D′−D)(I+VD)^{−1}`
  (exact increment; `D′ → D` gives the paper's `K̇_c = (I+DV)^{−1}Ḋ(I+VD)^{−1}`);
* **`inv_eq_one_sub`**: `U = 1 − V(DU)`, i.e. `(I+VD)^{−1} = I − VK_c` on the core.
-/

namespace PaperVerify.IM8.KcB

variable {R : Type*} [Ring R]

theorem push_through {D V U W : R} (hU : (1 + V * D) * U = 1) (hW : W * (1 + D * V) = 1) :
    W * D = D * U := by
  have e : (1 + D * V) * D = D * (1 + V * D) := by noncomm_ring
  calc W * D = W * D * ((1 + V * D) * U) := by rw [hU, mul_one]
    _ = W * (D * (1 + V * D)) * U := by noncomm_ring
    _ = W * ((1 + D * V) * D) * U := by rw [e]
    _ = (W * (1 + D * V)) * D * U := by noncomm_ring
    _ = D * U := by rw [hW, one_mul]

theorem Kc_increment {D D' V U U' W' : R} (hU : (1 + V * D) * U = 1)
    (hU' : (1 + V * D') * U' = 1) (hW' : W' * (1 + D' * V) = 1) (hUl : U * (1 + V * D) = 1) :
    D' * U' - D * U = W' * (D' - D) * U := by
  have hpt := push_through hU' hW'
  have e : D' - D = D' * (1 + V * D) - (1 + D' * V) * D := by noncomm_ring
  calc D' * U' - D * U = W' * D' - D * U := by rw [hpt]
    _ = W' * D' * ((1 + V * D) * U) - (W' * (1 + D' * V)) * D * U := by rw [hU, hW']; noncomm_ring
    _ = W' * (D' * (1 + V * D) - (1 + D' * V) * D) * U := by noncomm_ring
    _ = W' * (D' - D) * U := by rw [← e]

theorem inv_eq_one_sub {D V U : R} (hU : (1 + V * D) * U = 1) : U = 1 - V * (D * U) := by
  have : U + V * D * U = 1 := by rw [← hU]; noncomm_ring
  rw [← this]; noncomm_ring

end PaperVerify.IM8.KcB

#print axioms PaperVerify.IM8.KcB.Kc_increment
#print axioms PaperVerify.IM8.KcB.inv_eq_one_sub
