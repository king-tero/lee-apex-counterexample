import Apex.Palette
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Random symmetric sums indexed by the univariate functions on a vertex. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Module
open scoped Classical
namespace Apex

variable {n : ℕ} {K H : Type} [Field K] [AddCommGroup H] [Module K H] [Fintype H]

def tensor (v : Fin n → Dual K H) (c : H → K) : Colouring n K :=
  fun e => ∑ g, c g * ∏ x ∈ e, v x g

def restrictRows (v : Fin 9 → Dual K H) : (H → K) →ₗ[K] (Fin 3 → H) where
  toFun c i := ∑ g, (c g * ∏ j ∈ row i, v j g) • g
  map_add' c d := by
    funext i
    simp only [Pi.add_apply, add_mul, add_smul, sum_add_distrib]
  map_smul' b c := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_assoc,
      Finset.smul_sum, mul_smul]

end Apex
