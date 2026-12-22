import VTHam.Exits.Turns

/-!
Put disjoint families of turns onto a single table. Both families
can have empty blocks and need not use the same type of names.
-/

namespace VTHam.Exits.TurnFamily

noncomputable section
open SimpleGraph
open scoped Classical

variable {V C K : Type*} {P : TurnFamily V C} {Q : TurnFamily V K}

lemma item_inside (P : TurnFamily V C) (i : C) : (P.item i).points ⊆ P.ends :=
  Set.subset_iUnion (fun j => (P.item j).points) i

def combine (h : Disjoint P.ends Q.ends) : TurnFamily V (C ⊕ K) where
  item := Sum.elim P.item Q.item
  disjoint := by
    rintro (i|i) (j|j) hn
    · exact P.disjoint (fun e => hn (congrArg Sum.inl e))
    · exact h.mono (P.item_inside i) (Q.item_inside j)
    · exact h.symm.mono (Q.item_inside i) (P.item_inside j)
    · exact Q.disjoint (fun e => hn (congrArg Sum.inr e))

variable (h : Disjoint P.ends Q.ends)

lemma combination : (combine h).ends = P.ends ∪ Q.ends := by
  ext x
  simp only [ends, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i|j,hi⟩
    · exact .inl ⟨i,hi⟩
    · exact .inr ⟨j,hi⟩
  · rintro (⟨i,hi⟩|⟨j,hj⟩)
    · exact ⟨.inl i,hi⟩
    · exact ⟨.inr j,hj⟩

lemma graph_combine (w : C ⊕ K → Bool) :
    (combine h).graph w = P.graph (w ∘ Sum.inl) ⊔ Q.graph (w ∘ Sum.inr) := by
  ext x y
  simp only [graph, iSup_adj, sup_adj]
  constructor
  · rintro ⟨i|j,hi⟩
    · exact .inl ⟨i,hi⟩
    · exact .inr ⟨j,hi⟩
  · rintro (⟨i,hi⟩|⟨j,hj⟩)
    · exact ⟨.inl i,hi⟩
    · exact ⟨.inr j,hj⟩

variable [Finite V]

lemma left_edge (w : C ⊕ K → Bool) (x : (combine h).X)
    {i : C} (hi : (combine h).name x = .inl i) :
    ((P.item i).state (w (.inl i))).Adj x.val ((combine h).turn w x).val := by
  have e := (combine h).edge_at w x
  rw [hi] at e
  exact e

lemma right_edge (w : C ⊕ K → Bool) (x : (combine h).X)
    {j : K} (hj : (combine h).name x = .inr j) :
    ((Q.item j).state (w (.inr j))).Adj x.val ((combine h).turn w x).val := by
  have e := (combine h).edge_at w x
  rw [hj] at e
  exact e

end
end VTHam.Exits.TurnFamily
