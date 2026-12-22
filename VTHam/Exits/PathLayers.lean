import VTHam.Exits.Rows
import Chvatal.Access.Bundles

/-! The subcubic result in the precise ExitTree interface used by CFS. -/

namespace VTHam.Exits.PathLayers

open SimpleGraph Chvatal Chvatal.Access
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {Z U X : Set V} {t : ℕ}
  (P : PathLayers G Z U t)

include P in
/-- Restore the connecting edges and actually attach only the requested leaves.
All interior vertices lie in U. Every edge is in the input host G. -/
theorem exitTree_in [Finite V] (ht : 0 < t) (sub : X ⊆ Z) :
    ∃ T : ExitTree G X U, T.graph ≤ P.rails X ⊔ P.support.graph := by
  by_cases hz : Z.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hz
    let z : ↥Z := ⟨z₀, hz₀⟩
    obtain ⟨F, free, links⟩ := P.support.select ht (P.owner z) (P.big z)
    refine ⟨⟨P.joined X F, P.joined_sub X F, P.connected z sub links,
      fun _ _ h ↦ P.joined_mem h, P.joined_degree X free, ?_, ?_⟩,
      sup_le_sup le_rfl (Arc.matching_le F)⟩
    · intro x hx
      apply Set.ncard_le_one_iff_subsingleton.mpr
      intro y hy w hw
      exact P.forward_right (P.outside (sub hx) hy) (P.outside (sub hx) hw)
    · intro x hx y hy h
      exact Set.disjoint_left.mp P.apart (sub hy) (P.forward_mem (P.outside (sub hx) h)).2
  · refine ⟨⟨⊥, bot_le, fun x hx ↦ (hz ⟨x, sub hx⟩).elim, ?_, ?_,
      fun x hx ↦ (hz ⟨x, sub hx⟩).elim, fun x hx ↦ (hz ⟨x, sub hx⟩).elim⟩, bot_le⟩
    · intro x y h
      exact False.elim h
    · intro x
      simp

include P in
theorem exitTree [Finite V] (ht : 0 < t) (sub : X ⊆ Z) :
    Nonempty (ExitTree G X U) := by
  obtain ⟨T, _⟩ := P.exitTree_in ht sub
  exact ⟨T⟩

end VTHam.Exits.PathLayers
