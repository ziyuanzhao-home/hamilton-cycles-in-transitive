import VTHam.Exits.Phases
import Chvatal.Switches

/-!
Disjoint attachment paths, indexed by all vertices of the source set.
Both their physical graph and the matching obtained by replacing each
path by a single edge are retained. The latter need not be a subgraph
of the host.
-/

namespace VTHam.Exits

open SimpleGraph Chvatal Chvatal.SwitchPath
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {X : Set V} {x y : V}

structure Spokes (G : SimpleGraph V) (X : Set V) where
  tip : X → V
  route : ∀ i, G.Walk i.val (tip i)
  simple : ∀ i, (route i).IsPath
  ne : ∀ i, i.val ≠ tip i
  separated : Pairwise fun i j ↦ Disjoint {v | v ∈ (route i).support} {v | v ∈ (route j).support}

namespace Spokes

variable (P : Spokes G X)

def path (i : X) : SwitchPath G := ⟨i.val, P.tip i, P.route i, P.simple i, P.ne i⟩

def graph : SimpleGraph V := unionGraph P.path

def used : Set V := {v | ∃ i, v ∈ (P.path i).vertices}

def tips : Set V := Set.range P.tip

def interior : Set V := P.used \ (X ∪ P.tips)

lemma apart : Separated P.path := P.separated

lemma graph_le : P.graph ≤ G := unionGraph_le _

lemma unique {i j} (hx : x ∈ (P.path i).vertices) (hy : x ∈ (P.path j).vertices) :
    i = j := Classical.byContradiction fun hn ↦ Set.disjoint_left.mp (P.apart hn) hx hy

lemma start (i : X) : i.val ∈ (P.path i).vertices := (P.route i).start_mem_support

lemma finish (i : X) : P.tip i ∈ (P.path i).vertices := (P.route i).end_mem_support

lemma tips_injective : Function.Injective P.tip := by
  intro i j he
  apply P.unique (P.finish i)
  rw [he]
  exact P.finish j

lemma tips_off : Disjoint X P.tips := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨i, rfl⟩
  have e := P.unique (P.start ⟨_, hx⟩) (P.finish i)
  exact P.ne i (congrArg Subtype.val e.symm)

lemma ends (x : V) : x ∈ X ∪ P.tips ↔ ∃ i, x ∈ (P.path i).ends := by
  constructor
  · rintro (h | ⟨i, rfl⟩)
    · exact ⟨⟨x, h⟩, .inl rfl⟩
    · exact ⟨i, .inr rfl⟩
  · rintro ⟨i, h | h⟩
    · exact .inl ((show x = i.val from h).symm ▸ i.property)
    · exact .inr ⟨i, h.symm⟩

lemma ends_used : X ∪ P.tips ⊆ P.used := by
  intro v hv
  obtain ⟨i, hi⟩ := (P.ends v).mp hv
  exact ⟨i, (P.path i).ends_subset hi⟩

lemma degree_ends [Finite V] (hx : x ∈ X ∪ P.tips) : (P.graph.neighborSet x).ncard = 1 :=
  P.apart.degree_end ((P.ends _).mp hx)

lemma degree_inside [Finite V] (hx : x ∈ P.interior) : (P.graph.neighborSet x).ncard = 2 :=
  P.apart.degree_internal hx.1 (mt (P.ends _).mpr hx.2)

lemma degree_out [Finite V] (hx : x ∉ P.used) : (P.graph.neighborSet x).ncard = 0 :=
  degree_outside hx

lemma degree [Finite V] (v : V) :
    (P.graph.neighborSet v).ncard =
      if v ∈ X ∪ P.tips then 1 else if v ∈ P.used then 2 else 0 := by
  split
  next h => exact P.degree_ends h
  next h =>
    split
    next hu => exact P.degree_inside ⟨hu, h⟩
    next hu => exact P.degree_out hu

lemma reaches (i : X) : P.graph.Reachable i.val (P.tip i) :=
  (P.path i).reaches (le_unionGraph _ _) (P.start i) (P.finish i)

def compressed : SimpleGraph V where
  Adj x y := ∃ i : X, (x = i.val ∧ y = P.tip i) ∨ (x = P.tip i ∧ y = i.val)
  symm := ⟨by
    rintro _ _ ⟨i, h | h⟩
    · exact ⟨i, .inr h.symm⟩
    · exact ⟨i, .inl h.symm⟩⟩
  loopless := ⟨by
    rintro _ ⟨i, h | h⟩
    · exact P.ne i (h.1.symm.trans h.2)
    · exact P.ne i (h.2.symm.trans h.1)⟩

lemma jump (i : X) : P.compressed.Adj i.val (P.tip i) := ⟨i, .inl ⟨rfl, rfl⟩⟩

lemma from_start (i : X) : P.compressed.Adj i.val x ↔ P.tip i = x := by
  constructor
  · rintro ⟨j, h | h⟩
    · obtain rfl := Subtype.ext h.1
      exact h.2.symm
    · exact (Set.disjoint_left.mp P.tips_off i.property ⟨j, h.1.symm⟩).elim
  · rintro rfl
    exact P.jump _

lemma from_tip (i : X) : P.compressed.Adj (P.tip i) x ↔ i.val = x := by
  constructor
  · rintro ⟨j, h | h⟩
    · exact (Set.disjoint_left.mp P.tips_off j.property ⟨i, h.1⟩).elim
    · obtain rfl := P.tips_injective h.1
      exact h.2.symm
  · rintro rfl
    exact (P.jump _).symm

lemma compressed_match [Finite V] : MatchingOn P.compressed (X ∪ P.tips) := by
  intro v
  split
  next h =>
    rw [Set.ncard_eq_one]
    rcases h with h | ⟨i, rfl⟩
    · exact ⟨_, Set.ext fun w ↦ (P.from_start (x := w) ⟨v, h⟩).trans eq_comm⟩
    · exact ⟨_, Set.ext fun w ↦ (P.from_tip (x := w) i).trans eq_comm⟩
  next h =>
    rw [Set.ncard_eq_zero]
    apply Set.eq_empty_of_forall_notMem
    rintro w ⟨i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact h (.inl i.property)
    · exact h (.inr ⟨i, rfl⟩)

end Spokes
end VTHam.Exits
