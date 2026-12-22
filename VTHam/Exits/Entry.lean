import VTHam.Exits.Packets

/-!
An entrance path has already been chosen by the two Hall selections.
The end of the path can be any vertex of the packet. All additional
edges, including the four possible internal paths, must be edges of the
packing support, even if the ambient graph has extra edges.
-/

namespace VTHam.Exits

open SimpleGraph Chvatal

variable {V I : Type*} {G H : SimpleGraph V} {x : V}

/-- Edges and vertices of an access survive inclusion of one host in
another. No choice of new edges in the larger host is made. -/
def raiseItem (h : H ≤ G) (A : AccessedSwitch H x) : AccessedSwitch G x :=
  A.map (Hom.ofLE h) Function.injective_id

lemma raiseItem_vertices (h : H ≤ G) (A : AccessedSwitch H x) :
    (raiseItem h A).vertices = A.vertices := by
  change (A.map _ _).vertices = _
  rw [AccessedSwitch.map_vertices]
  exact Set.image_id _

lemma raiseItem_switch (h : H ≤ G) (A : AccessedSwitch H x) :
    (raiseItem h A).switch.vertices = A.switch.vertices := Set.image_id _

lemma raiseItem_access (h : H ≤ G) (A : AccessedSwitch H x) :
    (raiseItem h A).access.toSubgraph.spanningCoe ≤ H := by
  intro a b hab
  have e : A.access.toSubgraph.Adj a b := (Walk.adj_toSubgraph_mapLe h).mp hab
  exact A.access.toSubgraph.spanningCoe_le e

lemma raiseItem_edges (h : H ≤ G) (A : AccessedSwitch H x) (t b : Bool) :
    ((raiseItem h A).switch.pair t b).graph ≤ H := by
  intro a c h'
  have he : (A.switch.pair t b).graph.Adj a c := by
    cases b
    · exact (Walk.adj_toSubgraph_mapLe h).mp h'
    · exact (Walk.adj_toSubgraph_mapLe h).mp h'
  exact (A.switch.pair t b).walk.toSubgraph.spanningCoe_le he

/-- The arrival path stops at its first and only point of the packet. -/
structure Entry (G H : SimpleGraph V) (x : V) where
  packet : Packet H
  tip : V
  hit : tip ∈ packet.vertices
  route : G.Walk x tip
  simple : route.IsPath
  meet : ∀ z ∈ route.support, z ∈ packet.vertices → z = tip

namespace Entry

variable (e : Entry G H x)

def area := {z | z ∈ e.route.support} ∪ e.packet.vertices

/-- Exact information needed for the subsequent billing of the edges. -/
structure Retains (A : AccessedSwitch G x) : Prop where
  inside : A.vertices ⊆ e.area
  switch : A.switch.vertices ⊆ e.packet.vertices
  proper : x ∉ A.switch.vertices
  old : e.route.toSubgraph.spanningCoe ≤ A.access.toSubgraph.spanningCoe
  access : A.access.toSubgraph.spanningCoe ≤ e.route.toSubgraph.spanningCoe ⊔ H
  internal : ∀ t b, (A.switch.pair t b).graph ≤ H

theorem retain (h : H ≤ G) : ∃ A, e.Retains A := by
  obtain ⟨S, hs, hn, _⟩ := e.packet.enter e.hit
  let T := raiseItem h S
  have sub : T.vertices ⊆ e.packet.vertices := (raiseItem_vertices h S).le.trans hs
  have meet (z) (hz : z ∈ e.route.support) (ht : z ∈ T.vertices) : z = e.tip :=
    e.meet z hz (sub ht)
  refine ⟨T.prepend e.route e.simple meet, ?_, fun _ hx ↦ sub (.inl hx), ?_, ?_, ?_,
    raiseItem_edges h S⟩
  · rw [AccessedSwitch.prepend_vertices]
    exact Set.union_subset_union (Set.Subset.refl _) sub
  · intro hx
    have hm : x ∈ T.switch.vertices := hx
    have eq := meet x e.route.start_mem_support (.inl hm)
    have hn' : e.tip ∉ T.switch.vertices := by
      rw [show T.switch.vertices = S.switch.vertices from raiseItem_switch h S]
      exact hn
    exact hn' (Eq.mp (congrArg (fun z ↦ z ∈ T.switch.vertices) eq) hm)
  · intro a b hab
    change (e.route.append T.access).toSubgraph.Adj a b
    rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_append, List.mem_append]
    exact .inl (Walk.adj_toSubgraph_iff_mem_edges.mp hab)
  · intro a b hab
    change (e.route.append T.access).toSubgraph.Adj a b at hab
    rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_append, List.mem_append] at hab
    rcases hab with he | he
    · exact .inl (Walk.adj_toSubgraph_iff_mem_edges.mpr he)
    · exact .inr (raiseItem_access h S (Walk.adj_toSubgraph_iff_mem_edges.mpr he))

end Entry

end VTHam.Exits
