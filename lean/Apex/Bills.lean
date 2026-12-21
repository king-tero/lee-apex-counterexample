import Apex.Budget

/-! Summing costs over ordered edges and their lower-dimensional marginals. -/

set_option autoImplicit false
set_option warningAsError true

open Finset
open scoped Classical
namespace Apex

variable {n : ℕ}

theorem bill_xz (G : Host n) (f : Cost n) :
    bill G (fun a x y z w => f a x z y w) = bill G f := by
  unfold bill
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ => ?_
  exact congrArg (· * f a x z y w) (edge_eq G (by ext; simp only [mem_insert,mem_singleton]; tauto))

theorem bill_yz (G : Host n) (f : Cost n) :
    bill G (fun a x y z w => f a y z x w) = bill G f := by
  rw [← bill_xz G f]
  unfold bill
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ =>
    sum_congr rfl fun w _ => ?_
  exact congrArg (· * f a y z x w) (edge_eq G (by ext; simp only [mem_insert,mem_singleton]; tauto))

private theorem charge {x : ℝ} (hx : 0 ≤ x) (d : ℝ) : d * (x / d) ≤ x := by
  by_cases hd : d = 0
  · simpa only [hd, zero_mul] using hx
  exact (mul_div_cancel₀ x hd).le

theorem unit_total (G : Host n) (j : ℕ) :
    bill G (fun a x y z _ => unitScore G j a x y z) ≤ total G j := by
  unfold bill total
  refine sum_le_sum fun a _ => sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
  rw [← sum_mul, ← L_sum]
  exact charge (score_nonneg ..) _

end Apex
