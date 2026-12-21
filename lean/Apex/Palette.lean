import Apex.Pattern
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-! A marked base is an injection of the nine base labels together with a new
vertex. A bad mark has too many extensions with the very same colour vector. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Apex

def row : Fin 3 → Finset (Fin 9) := ![{0,1,3,4},{0,2,5,6},{1,2,7,8}]

theorem row_mem (i : Fin 3) : row i ∈ triangle := by revert i; decide +kernel
theorem row_card (i : Fin 3) : (row i).card = 4 := by revert i; decide +kernel

variable {n : ℕ} {K : Type}

abbrev Colouring (n : ℕ) (K : Type) := Finset (Fin n) → K

def colours (χ : Colouring n K) (f : Fin 9 ↪ Fin n) (a : Fin n) (i : Fin 3) : K :=
  χ (insert a ((row i).image f))

def outside (f : Fin 9 ↪ Fin n) (a : Fin n) : Prop := ∀ i, f i ≠ a

def copiesOf (χ : Colouring n K) (f : Fin 9 ↪ Fin n) (c : Fin 3 → K) : Finset (Fin n) :=
  univ.filter fun a => outside f a ∧ colours χ f a = c

abbrev Mark (n : ℕ) := (Fin 9 ↪ Fin n) × Fin n

def bad (χ : Colouring n K) (p : Mark n) : Prop :=
  outside p.1 p.2 ∧ 3375 < (copiesOf χ p.1 (colours χ p.1 p.2)).card

def badMarks (χ : Colouring n K) : Finset (Mark n) :=
  univ.filter (bad χ)

def markEdge (p : Mark n) : Finset (Fin n) := insert p.2 ((row 0).image p.1)

def clean (χ : Colouring n K) : Host n :=
  powersetCard 5 univ \ (badMarks χ).image markEdge

end Apex
