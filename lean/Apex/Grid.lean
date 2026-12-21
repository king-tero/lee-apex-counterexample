import Apex.Pattern
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! A block has one vertex in each of four disjoint integer grids. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
namespace Apex.Grid

abbrev Vec (k m : ℕ) := Fin k → Fin m
abbrev Param (k m : ℕ) := Vec k m × Vec k m
def order (k m : ℕ) : ℕ := 4 * (4*m)^k

variable {k m : ℕ}

def sq (d : Vec k m) : ℕ := ∑ i, (d i).val ^ 2

def params (k m r : ℕ) : Finset (Param k m) :=
  univ ×ˢ (univ.filter (fun d => sq d = r))

def code (k m : ℕ) : (Fin 4 × Vec k (4*m)) ≃ Fin (order k m) :=
  Fintype.equivFinOfCardEq (by simp [Vec, order])

def coord (p : Param k m) (i : Fin 4) (u : Fin k) : Fin (4*m) :=
  ⟨(p.1 u).val + i.val * (p.2 u).val, by
    have hx := (p.1 u).isLt
    have hd := (p.2 u).isLt
    have h := Nat.mul_le_mul_right (p.2 u).val (show i.val ≤ 3 by omega)
    omega⟩

def point (p : Param k m) (i : Fin 4) : Fin (order k m) := code k m (i, coord p i)

def block (p : Param k m) : Finset (Fin (order k m)) := univ.image (point p)

def graph (k m r : ℕ) : Host (order k m) := (params k m r).image block

theorem eq_index {p q : Param k m} {i j : Fin 4} (he : point p i = point q j) : i = j :=
  congrArg Prod.fst ((code k m).injective he)

theorem eq_coord {p q : Param k m} {i : Fin 4} (he : point p i = point q i) (u : Fin k) :
    (p.1 u).val + i.val * (p.2 u).val = (q.1 u).val + i.val * (q.2 u).val := by
  have hc : coord p i = coord q i := congrArg Prod.snd ((code k m).injective he)
  exact congrArg Fin.val (congrFun hc u)

theorem block_card (p : Param k m) : (block p).card = 4 := by
  rw [block, card_image_of_injective _ (fun _ _ => eq_index), card_univ, Fintype.card_fin]

theorem mem_params {p : Param k m} {r : ℕ} : p ∈ params k m r ↔ sq p.2 = r := by
  simp [params]

theorem uniform (k m r : ℕ) : Uniform 4 (graph k m r) := by
  intro e he
  obtain ⟨p, _, rfl⟩ := mem_image.mp he
  exact block_card p

end Apex.Grid
