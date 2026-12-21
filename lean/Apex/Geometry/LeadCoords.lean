import Apex.Geometry.Choices

set_option autoImplicit false
set_option warningAsError true

namespace Thresholds.Geo

open MvPolynomial Thresholds.Clean

variable {K σ τ : Type*} [Field K] {u v : ℕ}

def indepOn (p : Ideal (MvPolynomial σ K)) (e : τ → σ) (u : ℕ) : Prop :=
  ∃ c : Fin u → τ, AlgebraicIndependent K (fun i => Ideal.Quotient.mk p (X (e (c i))))

section
variable {p q : Ideal (MvPolynomial σ K)} {e : τ → σ}

theorem indepOn_shrink (h : v ≤ u) (hi : indepOn p e u) : indepOn p e v := by
  obtain ⟨c, hc⟩ := hi
  exact ⟨c ∘ Fin.castLE h, hc.comp _ (Fin.castLE_injective h)⟩

end

end Thresholds.Geo
