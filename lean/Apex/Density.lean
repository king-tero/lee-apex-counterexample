import Apex.Pattern
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-! The exponent is normalized by ordered homomorphism densities. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset
open scoped Classical
namespace Apex

def ratios : Set ℝ :=
  {s | ∃ (n : ℕ) (G : Host n), Uniform 4 G ∧ 0 < density G ∧ density G < 1 ∧
     s = Real.log (triangleDensity G) / Real.log (density G)}

def sidorenko : ℝ := sSup ratios

variable {n : ℕ}

def chord (G : Host n) (x y z w : Fin n) : ℝ :=
  if ({x,y,z,w} : Finset (Fin n)) ∈ G then 1 else 0

def shadow (G : Host n) (x y : Fin n) : ℝ := ∑ z, ∑ w, chord G x y z w

def volume (G : Host n) : ℝ := ∑ x, ∑ y, shadow G x y

def trace3 (G : Host n) : ℝ :=
  ∑ x, ∑ y, ∑ z, shadow G x y * shadow G x z * shadow G y z

theorem chord_nonneg (G : Host n) (x y z w : Fin n) : 0 ≤ chord G x y z w := by
  unfold chord
  split <;> norm_num

theorem chord_le_one (G : Host n) (x y z w : Fin n) : chord G x y z w ≤ 1 := by
  unfold chord
  split <;> norm_num

theorem shadow_nonneg (G : Host n) (x y : Fin n) : 0 ≤ shadow G x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => chord_nonneg ..

theorem volume_nonneg (G : Host n) : 0 ≤ volume G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => shadow_nonneg ..

theorem chord_eq (G : Host n) {x y z w u v i j : Fin n}
    (he : ({x,y,z,w} : Finset (Fin n)) = {u,v,i,j}) :
    chord G x y z w = chord G u v i j :=
  congrArg (fun t : Finset (Fin n) => if t ∈ G then 1 else (0 : ℝ)) he

end Apex
