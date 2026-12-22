import VTHam.Target.Balance

/-! # Recovering a completion from a prescribed Hamilton cycle -/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G P C : SimpleGraph V} {X S : Finset V}

omit [DecidableEq V] in
/-- A total graph certificate splits into the prescribed edges and exactly
the additional true edges, even when G already has edges inside S. -/
lemma completion_of_factor (hs : Supports S P)
    (hallowed : C ≤ G ⊔ P) (havoid : C.support ⊆ {v | v ∉ X})
    (hexact : ∀ v ∈ S, ∀ w ∈ S, C.Adj v w ↔ P.Adj v w)
    (hdeg : ∀ v ∉ X, C.degree v = 2)
    (hconn : ∀ v ∉ X, ∀ w ∉ X, C.Reachable v w) :
    Completion G X S P (C \ P) := by
  have hsub : P ≤ C := fun {v w} e => (hexact v (hs e).1 w (hs e).2).mpr e
  have heq : C \ P ⊔ P = C := by rw [sdiff_sup_self, sup_of_le_left hsub]
  have hd : Disjoint (C \ P) P :=
    SimpleGraph.disjoint_left.mpr fun _ _ e => e.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v w e
    exact (show G.Adj v w ∨ P.Adj v w from hallowed e.1).resolve_right e.2
  · intro v w e
    exact ⟨havoid e.1.left_mem_support, havoid e.1.right_mem_support⟩
  · intro v w e hm
    exact e.2 ((hexact v hm.1 w hm.2).mp e.1)
  · intro v hv
    rw [← disjoint_degree_add hd, ← ncard_neighborSet, heq, ncard_neighborSet]
    exact hdeg v hv
  · rw [heq]
    exact hconn

/-- The deleted vertices may be reinstated as isolated vertices. -/
lemma PrescribedCycle.completion (hc : PrescribedCycle G X S P)
    (hs : Supports S P) (hx : Disjoint X S) :
    ∃ F, Completion G X S P F := by
  obtain ⟨v,p,hp,he⟩ := hc
  let U : Set V := {w | w ∉ X}
  let D : SimpleGraph U := p.toSubgraph.spanningCoe
  let C : SimpleGraph V := D.spanningCoe
  have hco (a b : U) : C.Adj a.val b.val ↔ p.toSubgraph.Adj a b :=
    map_adj_apply (G := D) (f := Function.Embedding.subtype (· ∈ U)) (a := a) (b := b)
  have hmem : C.support ⊆ U := by
    rw [show C = D.spanningCoe from rfl, support_spanningCoe]
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  refine ⟨C \ P, completion_of_factor hs ?_ hmem ?_ ?_ ?_⟩
  · intro a b e
    let x : U := ⟨a,hmem e.left_mem_support⟩
    let y : U := ⟨b,hmem e.right_mem_support⟩
    exact p.toSubgraph.adj_sub ((hco x y).mp e)
  · intro a ha b hb
    let x : U := ⟨a,fun h => Finset.disjoint_left.mp hx h ha⟩
    let y : U := ⟨b,fun h => Finset.disjoint_left.mp hx h hb⟩
    exact (hco x y).trans (he x y ha hb)
  · intro a ha
    let x : U := ⟨a,ha⟩
    let f : U ↪ V := Function.Embedding.subtype (· ∈ U)
    rw [← ncard_neighborSet]
    change ((D.map f).neighborSet (f x)).ncard = 2
    rw [neighborSet_map, Set.ncard_image_of_injective _ f.injective]
    exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support x)
  · intro a ha b hb
    let x : U := ⟨a,ha⟩
    let y : U := ⟨b,hb⟩
    let f : p.toSubgraph.coe →g C :=
      ⟨fun z => z.val.val, fun {i j} e => (hco i.val j.val).mpr e⟩
    have hx' : x ∈ p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr (hp.mem_support x)
    have hy' : y ∈ p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr (hp.mem_support y)
    exact (p.toSubgraph_connected ⟨x,hx'⟩ ⟨y,hy'⟩).map f

theorem PrescribedCycle.balanced (hc : PrescribedCycle G X S P)
    (hs : Supports S P) (hx : Disjoint X S) : Balanced G X P := by
  obtain ⟨_,h⟩ := hc.completion hs hx
  exact h.balanced

theorem prescribedCycle_iff_completion (hs : Supports S P) (hx : Disjoint X S)
    (hne : ∃ v, v ∉ X) :
    PrescribedCycle G X S P ↔ ∃ F, Completion G X S P F :=
  ⟨fun h => h.completion hs hx, fun ⟨_,h⟩ => h.prescribedCycle hs hx hne⟩

end VTHam.Target
