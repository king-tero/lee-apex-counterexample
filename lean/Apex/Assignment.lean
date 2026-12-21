import Apex.Uniformity
import Apex.Geometry.ColourFull

/-! Restrict a polynomial colouring to an arbitrary set of n points. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Finset Module
open Thresholds Thresholds.Clean Thresholds.Colour Thresholds.Geo
open scoped Classical
namespace Apex

variable {n : ℕ} {K : Type} [Field K] [Fintype K]

abbrev Space (K : Type) [Field K] := ↥(polyT K 3 0 15)

def samples (s : Fin n ↪ Point K 3 0) (i : Fin n) : Dual K (Space K) :=
  evaluation K (polyT K 3 0 15) (s i)

omit [Fintype K] in
theorem independent (s : Fin n ↪ Point K 3 0) (f : Fin 9 ↪ Fin n) :
    LinearIndependent K (samples s ∘ f) :=
  full_strong_degree (S := 3) K (show 9 ≤ 15 by decide) 9 le_rfl
    (s ∘ f) (s.injective.comp f.injective) (fun _ => Set.mem_univ _)

def failure (b : Point K 3 0) : Set (Fin 3 → Space K) :=
  {f | 3375 < {x | ∀ i, evaluation K (polyT K 3 0 15) x (f i) =
    evaluation K (polyT K 3 0 15) b (f i)}.ncard}

theorem bad_subset [Fintype (Space K)] (s : Fin n ↪ Point K 3 0) (p : Mark n) :
    {c : Space K → K | bad (tensor (samples s) c) p} ⊆
      restrictRows (samples s ∘ p.1) ⁻¹' failure (s p.2) := by
  rintro c ⟨ho,hb⟩
  rw [← Set.ncard_coe_finset] at hb
  refine hb.trans_le (Set.ncard_le_ncard_of_injOn s ?_ s.injective.injOn)
  intro a ha
  obtain ⟨_,ha,he⟩ := mem_filter.mp ha
  intro i
  exact (insert_value (samples s) c p.1 ha i).symm.trans
    ((congrFun he i).trans (insert_value (samples s) c p.1 ho i))

omit [Field K] in
theorem space_available (hn : n ≤ (Fintype.card K)^3) :
    Nonempty (Fin n ↪ Point K 3 0) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Point] using hn

end Apex
