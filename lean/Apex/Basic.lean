import Apex.Pattern
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-! Ordered edge degrees, private pairs, and their weights. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical
open Finset

namespace Apex

variable {n : ℕ}

def E (G : Host n) (a x y : Fin n) (p : Pair n) : Prop :=
  insert a ({x,y,p.1,p.2} : Finset (Fin n)) ∈ G

def edge (G : Host n) (a x y z w : Fin n) : ℝ :=
  if E G a x y (z,w) then 1 else 0

def L (G : Host n) (x y z w : Fin n) : ℝ := ∑ a, edge G a x y z w

def D (G : Host n) (a x y : Fin n) : ℝ := ∑ z, ∑ w, edge G a x y z w

def B (G : Host n) (x y : Fin n) : ℝ := ∑ a, D G a x y

def mass (G : Host n) : ℝ := ∑ a, ∑ x, ∑ y, D G a x y

def Fresh (S : Finset (Fin n)) (p : Pair n) : Prop := p.1 ∉ S ∧ p.2 ∉ S

def wt (G : Host n) (x y : Fin n) (p : Pair n) : ℝ := L G x y p.1 p.2 / B G x y

def rootWt (G : Host n) (x y : Fin n) (p : Pair n) : ℝ := (wt G x y p)^(1/3:ℝ)

def veto (j : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  if j = 0 then ∅ else S

def leaf (G : Host n) (a x y : Fin n) (S : Finset (Fin n)) (p : Pair n) : ℝ :=
  if E G a x y p ∧ Fresh S p then rootWt G x y p else 0

def Fits (G : Host n) (j : ℕ) (a x y z : Fin n) (p q r : Pair n) : Prop :=
  (E G a x y p ∧ Fresh (veto j {z}) p) ∧
  (E G a x z q ∧ Fresh (veto j {y,p.1,p.2}) q) ∧
  (E G a y z r ∧ Fresh (veto j {x,p.1,p.2,q.1,q.2}) r)

def apices (G : Host n) (j : ℕ) (f : Fin 9 → Fin n) : Finset (Fin n) :=
  univ.filter fun a => Fits G j a (f 0) (f 1) (f 2) (f 3,f 4) (f 5,f 6) (f 7,f 8)

def moment (G : Host n) (j : ℕ) : ℝ :=
  ∑ f : Fin 9 → Fin n, ((apices G j f).card : ℝ)^(3/2:ℝ)

def score (G : Host n) (j : ℕ) (a x y z : Fin n) : ℝ :=
  ∑ p, leaf G a x y (veto j {z}) p *
    ∑ q, leaf G a x z (veto j {y,p.1,p.2}) q *
      ∑ r, leaf G a y z (veto j {x,p.1,p.2,q.1,q.2}) r

def total (G : Host n) (j : ℕ) : ℝ := ∑ a, ∑ x, ∑ y, ∑ z, score G j a x y z

theorem edge_nonneg (G : Host n) (a x y z w : Fin n) : 0 ≤ edge G a x y z w := by
  unfold edge
  split <;> norm_num

theorem L_nonneg (G : Host n) (x y z w : Fin n) : 0 ≤ L G x y z w :=
  sum_nonneg fun _ _ => edge_nonneg ..

theorem D_nonneg (G : Host n) (a x y : Fin n) : 0 ≤ D G a x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => edge_nonneg ..

theorem B_nonneg (G : Host n) (x y : Fin n) : 0 ≤ B G x y :=
  sum_nonneg fun _ _ => D_nonneg ..

theorem mass_nonneg (G : Host n) : 0 ≤ mass G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => D_nonneg ..

theorem wt_nonneg (G : Host n) (x y : Fin n) (p : Pair n) : 0 ≤ wt G x y p :=
  div_nonneg (L_nonneg ..) (B_nonneg ..)

theorem rootWt_nonneg (G : Host n) (x y : Fin n) (p : Pair n) : 0 ≤ rootWt G x y p :=
  Real.rpow_nonneg (wt_nonneg ..) _

theorem rootWt_cube (G : Host n) (x y : Fin n) (p : Pair n) : rootWt G x y p ^ 3 = wt G x y p := by
  simpa only [rootWt, Nat.cast_ofNat, one_div] using
    Real.rpow_inv_natCast_pow (wt_nonneg G x y p) (by decide : (3:ℕ) ≠ 0)

theorem leaf_nonneg (G : Host n) (a x y : Fin n) (S : Finset (Fin n)) (p : Pair n) :
    0 ≤ leaf G a x y S p := by
  unfold leaf
  split
  · exact rootWt_nonneg ..
  · exact le_rfl

theorem edge_eq (G : Host n) {a x y z w b u v i j : Fin n}
    (he : ({a,x,y,z,w} : Finset (Fin n)) = {b,u,v,i,j}) :
    edge G a x y z w = edge G b u v i j := by
  have he' : E G a x y (z,w) = E G b u v (i,j) := congrArg (· ∈ G) he
  unfold edge
  simp only [he']

theorem edge_swap (G : Host n) (a x y z w : Fin n) :
    edge G a x y z w = edge G w x y z a := by
  apply edge_eq
  ext i
  simp only [mem_insert, mem_singleton]
  tauto

theorem L_sum (G : Host n) (a x y z : Fin n) :
    L G a x y z = ∑ w, edge G a x y z w := by
  apply sum_congr rfl
  intro w _
  apply edge_eq
  ext i
  simp only [mem_insert, mem_singleton]
  tauto

theorem sum_L (G : Host n) (a x y : Fin n) :
    ∑ z, L G a x y z = D G a x y := by
  simp_rw [L_sum]
  rfl

theorem B_sum (G : Host n) (x y : Fin n) :
    B G x y = ∑ p : Pair n, L G x y p.1 p.2 := by
  unfold B D L
  rw [Fintype.sum_prod_type]
  simp only
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_comm

theorem D_card (G : Host n) (a x y : Fin n) :
    D G a x y = ((univ.filter fun p => E G a x y p).card : ℝ) := by
  rw [← sum_boole, Fintype.sum_prod_type]
  rfl

theorem weight_upper (G : Host n) (x y : Fin n) : (∑ p, wt G x y p) ≤ 1 := by
  unfold wt
  rw [← sum_div, ← B_sum]
  exact div_self_le_one _

end Apex
