import VTHam.Columns.Threads
import VTHam.Columns.Segments

/-!
Restoring every interior vertex. Nothing can be left over inside a
component disjoint from the terminals, since every vertex reaches a
port and every port has a terminal continuation.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical

namespace VTHam.Columns
variable {V X P : Type*} {A : Ports P X} {v : X → V} {p : P → V}
  {J K : SimpleGraph V} {U B : Set V}

structure Physical (A : Ports P X) (v : X → V) (p : P → V)
    (J K : SimpleGraph V) (U B : Set V) : Prop where
  inj : Function.Injective v
  rails : Segments J U (Set.range p)
  fixed : Segments K B (Set.range p ∪ Set.range v)
  meet : U ∩ B = Set.range p
  apart : Disjoint (Set.range p) (Set.range v)
  disjoint : Disjoint J K
  run : ∀ i, J.Reachable (p i) (p (A.rail i))
  enter : ∀ x, K.Reachable (v x) (p (A.enter x))
  turn : ∀ i j, A.turn i = .inr j → K.Reachable (p i) (p j)

namespace Physical
variable (D : Physical A v p J K U B)
include D

lemma along {i j} (h : A.Path i j) : (J ⊔ K).Reachable (p i) (p j) := by
  induction h with
  | stay => exact .rfl
  | push e _ ih =>
    exact ((D.run _).mono le_sup_left).trans (((D.turn _ _ e).mono le_sup_right).trans ih)

lemma follow (i : P) : (J ⊔ K).Reachable (p i) (v (A.finish i)) := by
  have e := D.along (A.to_end i)
  have h := (D.run (A.enter (A.finish i))).symm.mono (show J ≤ J ⊔ K from le_sup_left)
  exact e.trans (h.trans ((D.enter _).symm.mono le_sup_right))

lemma reaches (x : V) (hx : x ∈ U ∪ B) :
    ∃ y, (J ⊔ K).Reachable x (v y) := by
  rcases hx with hx|hx
  · obtain ⟨_,⟨i,rfl⟩,e⟩ := D.rails.reaches _ hx
    exact ⟨_, (e.mono le_sup_left).trans (D.follow _)⟩
  · obtain ⟨z,hz,e⟩ := D.fixed.reaches _ hx
    rcases hz with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨_, (e.mono le_sup_right).trans (D.follow _)⟩
    · exact ⟨i,e.mono le_sup_right⟩

variable [Fintype V]

theorem degrees : Degrees (J ⊔ K) (U ∪ B) (Set.range v) := by
  have common : U ∩ B = Set.range p ∩ (Set.range p ∪ Set.range v) := by
    rw [D.meet,Set.inter_eq_self_of_subset_left Set.subset_union_left]
  have eq : (Set.range p \ (Set.range p ∪ Set.range v)) ∪
      ((Set.range p ∪ Set.range v) \ Set.range p) = Set.range v := by
    ext x
    constructor
    · rintro (⟨h,e⟩|⟨h,e⟩)
      · exact (e (.inl h)).elim
      · exact h.resolve_left e
    · intro h
      exact .inr ⟨.inr h,Set.disjoint_right.mp D.apart h⟩
  have h := D.rails.toDegrees.glue D.fixed.toDegrees common D.disjoint
  rwa [eq] at h

theorem threads : Threads A v (J ⊔ K) where
  one := D.inj
  ends x := D.degrees.at_end ⟨x,rfl⟩
  internal _ hy hn := D.degrees.at_middle (D.degrees.support ▸ hy) hn
  paired x := ((D.enter x).mono le_sup_right).trans (D.follow _)
  exposed y hy := D.reaches y (D.degrees.support ▸ hy)

end Physical
end VTHam.Columns
