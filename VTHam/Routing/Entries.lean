import VTHam.Routing.Attach
import VTHam.Routing.DoubleHall
import VTHam.Exits.Packing
import VTHam.Exits.Entry

/-!
The matching chosen in the doubled Hall argument specifies a prescribed
edge at each root. The lists live only in the switch layers. This file
transfers the access paths to the ambient graph without giving them
permission to use its other edges.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical

namespace VTHam.Routing
open Exits

variable {V I E : Type*} {G H Γ : SimpleGraph V} {Z L : Set V}
  {b : ℕ} {x : V}

abbrev parts (P : PacketPacking H Z b) : P.blocks → Set V := Subtype.val

theorem fromPackets (P : PacketPacking H Z b) (hb : 1 ≤ b) :
    Packing Z P.uncovered (parts P) b := by
  refine ⟨hb, fun _ h ↦ h.1, fun i ↦ P.inside _ i.property, ?_, ?_, ?_,
    fun i ↦ P.small _ i.property⟩
  · intro y hy
    by_cases h : y ∈ ⋃₀ P.blocks
    · obtain ⟨S, hs, hy'⟩ := h
      exact .inr ⟨⟨S, hs⟩, hy'⟩
    · exact .inl ⟨hy, h⟩
  · exact fun i ↦ Set.disjoint_left.mpr fun _ hy ↦ P.outside hy i
  · exact fun i j hn ↦ P.disjoint i.property j.property fun e ↦ hn (Subtype.ext e)

namespace Route

variable {P : PacketPacking H Z b} (p : Route Γ P.uncovered (parts P) L)
  (hb : 1 ≤ b) (sub : Γ ≤ G) (out : x ∉ Z) (edge : G.Adj x p.first)

def entry (hb : 1 ≤ b) (sub : Γ ≤ G) (out : x ∉ Z) (edge : G.Adj x p.first) :
    Entry G H x where
  packet := P.item p.block
  tip := p.last
  hit := by rw [P.used]; exact p.final_mem
  route := p.attach sub edge
  simple := p.simple_attach sub edge (fun h ↦ out (p.inside (fromPackets P hb) h))
  meet := by
    rw [P.used]
    exact p.attach_hits sub edge (fromPackets P hb) (fun h ↦ out (p.inside (fromPackets P hb) h))

@[simp] lemma area_entry : (p.entry hb sub out edge).area = insert x p.area := by
  unfold Entry.area
  change {v | v ∈ (p.attach sub edge).support} ∪ (P.item p.block).vertices = _
  rw [P.used]
  exact p.attach_area sub edge

lemma packet_entry : (p.entry hb sub out edge).packet.vertices ⊆ Z := by
  change (P.item p.block).vertices ⊆ _
  rw [P.used]
  exact P.inside _ p.block.property

lemma entry_nonempty : ¬(p.entry hb sub out edge).route.Nil := Walk.not_nil_cons

@[simp] lemma entry_first : (p.entry hb sub out edge).route.snd = p.first :=
  Walk.snd_cons _ _

lemma entry_support {K : SimpleGraph V} (hk : K.Adj x p.first) :
    (p.entry hb sub out edge).route.toSubgraph.spanningCoe ≤ K ⊔ Γ := by
  intro a c h
  change (p.attach sub edge).toSubgraph.Adj a c at h
  rw [Walk.adj_toSubgraph_iff_mem_edges, edges_attach, List.mem_cons] at h
  rcases h with he | he
  · left
    rw [← SimpleGraph.mem_edgeSet, he]
    exact hk
  · right
    exact p.path.toSubgraph.spanningCoe_le (Walk.adj_toSubgraph_iff_mem_edges.mpr he)

end Route

end VTHam.Routing
