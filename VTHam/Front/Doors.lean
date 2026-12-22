import VTHam.Columns.Circuit
import VTHam.Cuts.Select
import VTHam.Join.Witness

/-!
The matching edges eligible for cutting have ordinary labels.
Consequently none of the gate pairs can be lost at a cut.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
namespace VTHam.Front
open Join Columns Cuts Chvatal.Access

variable {V K E I : Type} [Fintype V] [DecidableEq V]
  {G C P : SimpleGraph V} {X S : Finset V} {k q m : ℕ}
  {A B : Circuit V k} {H D : K → SimpleGraph V} {free : Set V}

structure Doors (G : SimpleGraph V) (S : Finset V) (A B : Circuit V k)
    (H D : K → SimpleGraph V) (free : Set V) (q : ℕ) where
  cycles : ∀ i, (H i).IsCycles
  real : ∀ i, H i ≤ G
  off : ∀ i, Disjoint (H i).support (↑S : Set V)
  sep : Separated H
  sub : ∀ i, D i ≤ H i
  matching : ∀ i x, x ∈ (H i).support → (D i).degree x = 1
  used : ∀ i, D i ≤ A.O ⊔ B.graph
  label : ∀ i, ∃ c, ¬ A.choice.ordinary c ∧ ∀ x,
    (D i).Adj (A.v x) (A.v (A.choice.F A.w x)) → A.choice.label x = c
  isolated : ∀ i ⦃x y⦄, (H i).Adj x y → ¬(D i).Adj x y →
    x ∈ B.graph.support → y ∉ B.graph.support
  routes : FreeRoutes B.graph D free
  freeEnd : ∀ ⦃x y⦄, B.O.Adj x y → x ∈ free ∨ y ∈ free
  small : ∀ i, (H i).support.ncard ≤ q

def Ordinary (A : Circuit V k) (C : SimpleGraph V) : Prop :=
  ∀ ⦃x y⦄, C.Adj x y → ∃ i, A.choice.ordinary (A.choice.label i) ∧
    x = A.v i ∧ y = A.v (A.choice.F A.w i)

namespace Ordinary

lemma sub (h : Ordinary A C) : C ≤ A.O := by
  intro x y e
  obtain ⟨i,_,rfl,rfl⟩ := h e
  exact A.marks.edge i

lemma mono {L : SimpleGraph V} (h : Ordinary A C) (le : L ≤ C) :
    Ordinary A L := fun _ _ e ↦ h (le e)

end Ordinary

namespace Doors
variable (g : Doors G S A B H D free q)
include g

lemma separated : Separated D :=
  fun a b h ↦ (g.sep h).mono (support_mono (g.sub a)) (support_mono (g.sub b))

lemma uncut (cut : Ordinary A C) (i) : Disjoint (D i) C := by
  refine SimpleGraph.disjoint_left.mpr ?_
  intro x y e f
  obtain ⟨j,hj,rfl,rfl⟩ := cut f
  obtain ⟨c,hn,h⟩ := g.label i
  exact hn ((h j e) ▸ hj)

lemma keep (cut : Ordinary A C) (i) : D i ≤ (A.graph \ C) ⊔ B.graph := by
  intro x y e
  rcases g.used i e with e'|e'
  · exact .inl ⟨A.marked_le e',SimpleGraph.disjoint_left.mp (g.uncut cut i) _ _ e⟩
  · exact .inr e'

lemma outside (sep : Disjoint A.graph.support B.graph.support) :
    ∀ i ⦃x y⦄, (D i).Adj x y → ¬A.J.Adj x y := by
  intro i x y e h
  rcases g.used i e with e'|e'
  · exact SimpleGraph.disjoint_left.mp A.disjoint x y h e'
  · exact Set.disjoint_left.mp sep (A.real_le h).left_mem_support e'.left_mem_support

def witness [Finite K] {r : I → V} {U : Set V} {M : Prepared G r U}
    (tables : Tables M X S P A.graph B.graph C)
    (cut : Ordinary A C) (cover : A.track.Covered C.edgeSet m)
    (short : 2*m ≤ k) (space : 2*q^2+2 < k) : Witness G X S P where
  I := I
  r := r
  E := U
  M := M
  A := A.graph
  B := B.graph
  C := C
  tables := tables
  K := K
  finiteK := inferInstance
  gates := H
  pairs := D
  cycles := g.cycles
  real := g.real
  off := g.off
  sep := g.sep
  sub := g.sub
  matching := g.matching
  used := g.keep cut
  once i := by
    obtain ⟨c,nc,tag⟩ := g.label i
    exact A.opposite cover short (g.outside tables.apart i) nc tag
  isolated := g.isolated
  ordinary := B.O
  free := free
  routes := g.routes
  part := B.marked_le
  ordinaryMatching := B.matching
  freeEnd := g.freeEnd
  q := q
  k := k
  margin := space
  large := B.count_ordinary
  small := g.small
  short := A.cells.visits_le cover g.separated (g.outside tables.apart) short

end Doors
end VTHam.Front
