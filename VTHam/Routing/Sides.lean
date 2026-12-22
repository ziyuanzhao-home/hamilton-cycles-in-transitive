import VTHam.Routing.Entries

/-!
Combining the two independent systems of paths, one on each side of the
same cut. The final index type is a pair of copies of the cut index set.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical

namespace VTHam.Routing
open Exits

variable {V I E : Type*} {G H Γ K : SimpleGraph V} {Z L : Set V}
  {b : ℕ} {x : V} {a z : I → V}

structure Approaches (G H K : SimpleGraph V) (Z : Set V) (a z : I → V) where
  e : ∀ i, Entry G H (a i)
  apart : Pairwise (fun i j ↦ Disjoint (e i).area (e j).area)
  inside : ∀ i, (e i).area ⊆ insert (a i) Z
  packets : ∀ i, (e i).packet.vertices ⊆ Z
  nonempty : ∀ i, ¬(e i).route.Nil
  first : ∀ i, (e i).route.snd = z i
  support : ∀ i, (e i).route.toSubgraph.spanningCoe ≤ K ⊔ H

theorem fromRoutes {P : PacketPacking H Z b} {A : I → Set V}
    (q : Routes Γ P.uncovered (parts P) A)
    (hb : 1 ≤ b) (sub : Γ ≤ H) (inc : H ≤ G)
    (inj : Function.Injective a) (out : ∀ i, a i ∉ Z)
    (starts : ∀ i, (q.get i).first = z i)
    (edges : ∀ i, K.Adj (a i) (z i)) (below : K ≤ G) :
    Nonempty (Approaches G H K Z a z) := by
  have hk (i) : K.Adj (a i) (q.get i).first := by rw [starts]; exact edges i
  let c := sub.trans inc
  refine ⟨⟨fun i ↦ (q.get i).entry hb c (out i) (below (hk i)), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j ne
    rw [Route.area_entry, Route.area_entry]
    exact q.attach_disjoint (fromPackets P hb) inj out ne
  · intro i
    rw [Route.area_entry]
    exact Set.insert_subset_insert ((q.get i).inside (fromPackets P hb))
  · exact fun i ↦ (q.get i).packet_entry hb c (out i) (below (hk i))
  · exact fun i ↦ (q.get i).entry_nonempty hb c (out i) (below (hk i))
  · intro i
    rw [Route.entry_first, starts]
  · exact fun i ↦ ((q.get i).entry_support hb c (out i) (below (hk i)) (hk i)).trans
      (sup_le_sup le_rfl sub)

variable {U Z₁ Z₂ : Set V} {a₁ a₂ z₁ z₂ : I → V}

theorem both_sides (l : Approaches G H K Z₁ a₁ z₁) (r : Approaches G H K Z₂ a₂ z₂)
    (dis : Disjoint Z₁ Z₂) (cross : ∀ i j, a₁ i ≠ a₂ j)
    (o₁ : ∀ i, a₁ i ∉ Z₂) (o₂ : ∀ i, a₂ i ∉ Z₁) :
    Nonempty (Approaches G H K (Z₁ ∪ Z₂) (Sum.elim a₁ a₂) (Sum.elim z₁ z₂)) := by
  have mixed (i j : I) : Disjoint (l.e i).area (r.e j).area := by
    refine Disjoint.mono (l.inside i) (r.inside j) (Set.disjoint_left.mpr ?_)
    rintro v (hv | hv) (hw | hw)
    · exact cross i j (hv.symm.trans hw)
    · exact o₁ i (hv ▸ hw)
    · exact o₂ j (hw ▸ hv)
    · exact Set.disjoint_left.mp dis hv hw
  let f (i : I ⊕ I) : Entry G H (Sum.elim a₁ a₂ i) := by
    cases i with
    | inl i => exact l.e i
    | inr i => exact r.e i
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (i|i) (j|j) ne
    · exact l.apart (fun h ↦ ne (congrArg Sum.inl h))
    · exact mixed i j
    · exact (mixed j i).symm
    · exact r.apart (fun h ↦ ne (congrArg Sum.inr h))
  · rintro (i|i)
    · exact (l.inside i).trans (Set.insert_subset_insert Set.subset_union_left)
    · exact (r.inside i).trans (Set.insert_subset_insert Set.subset_union_right)
  · rintro (i|i)
    · exact (l.packets i).trans Set.subset_union_left
    · exact (r.packets i).trans Set.subset_union_right
  · rintro (i|i)
    · exact l.nonempty i
    · exact r.nonempty i
  · rintro (i|i)
    · exact l.first i
    · exact r.first i
  · rintro (i|i)
    · exact l.support i
    · exact r.support i

end VTHam.Routing
