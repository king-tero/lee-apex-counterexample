import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The three four-sets of the loose triangle and the ordinary, unlabelled hosts. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Apex

abbrev Host (n : ℕ) := Finset (Finset (Fin n))
abbrev Pair (n : ℕ) := Fin n × Fin n

def triangle : Host 9 :=
  {{0,1,3,4}, {0,2,5,6}, {1,2,7,8}}

variable {n : ℕ}

def Uniform (r : ℕ) (G : Host n) : Prop :=
  ∀ e ∈ G, e.card = r

def Hom (G : Host n) (f : Fin 9 → Fin n) : Prop :=
  ∀ e ∈ triangle, e.image f ∈ G

def Cone (G : Host n) (t : ℕ) : Prop :=
  ∃ f : Fin 9 ↪ Fin n, ∃ a : Fin t ↪ Fin n, (∀ i j, f i ≠ a j) ∧
    ∀ e ∈ triangle, ∀ j, insert (a j) (e.image f) ∈ G

def Partite : Prop :=
  ∃ f : Fin 9 → Fin 4, ∀ e ∈ triangle, e.image f = Finset.univ

open scoped Classical in
def homCount (G : Host n) : ℕ :=
  (Finset.univ.filter (Hom G)).card

def density (G : Host n) : ℝ := 24 * (G.card : ℝ) / (n : ℝ)^4

def triangleDensity (G : Host n) : ℝ := (homCount G : ℝ) / (n : ℝ)^9

end Apex
