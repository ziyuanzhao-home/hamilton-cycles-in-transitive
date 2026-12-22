import VTHam.Exits.Phases
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Algebra.Ring.Parity

/-!
A gate or ordinary cycle in the packing graph Γ comes with its cyclic
walk and its two alternating matchings. All graphs retain the original
vertex type. In particular the matchings have degree zero off the cycle.
-/

namespace VTHam.Exits

open SimpleGraph
open scoped Classical

variable {V : Type*} {Γ J : SimpleGraph V} {x y : V}

structure Ring (Γ : SimpleGraph V) where
  base : V
  walk : Γ.Walk base base
  cycle : walk.IsCycle
  even : Even walk.length
  old : SimpleGraph V
  new : SimpleGraph V
  split : old ⊔ new = walk.toSubgraph.spanningCoe
  disjoint : Disjoint old new
  default_match : MatchingOn old (Short.vertices walk)
  alternate_match : MatchingOn new (Short.vertices walk)

namespace Ring

variable (C : Ring Γ)

def points : Set V := Short.vertices C.walk
def graph : SimpleGraph V := C.old ⊔ C.new

def state (b : Bool) := if b then C.new else C.old

lemma state_match (b : Bool) : MatchingOn (C.state b) C.points := by
  cases b
  · exact C.default_match
  · exact C.alternate_match

lemma nonempty : C.points.Nonempty := ⟨_, C.walk.start_mem_support⟩

lemma graph_le : C.graph ≤ Γ := C.split.le.trans C.walk.toSubgraph.spanningCoe_le

lemma old_le : C.old ≤ Γ := le_sup_left.trans C.graph_le

lemma new_le : C.new ≤ Γ := le_sup_right.trans C.graph_le

lemma state_le (b : Bool) : C.state b ≤ Γ := by
  cases b
  · exact C.old_le
  · exact C.new_le

lemma size : C.points.ncard = C.walk.length := by
  have eq : C.points = (↑C.walk.support.tail.toFinset : Set V) := by
    ext v
    rw [Finset.mem_coe, List.mem_toFinset]
    change v ∈ C.walk.support ↔ v ∈ C.walk.support.tail
    constructor
    · intro h
      rw [← C.walk.cons_tail_support, List.mem_cons] at h
      exact h.elim (fun e ↦ e.symm ▸ C.walk.end_mem_tail_support C.cycle.not_nil) id
    · exact List.mem_of_mem_tail
  rw [eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup C.cycle.support_nodup,
    List.length_tail, Walk.length_support, Nat.add_sub_cancel]

lemma connected (hx : x ∈ C.points) (hy : y ∈ C.points) : C.graph.Reachable x y := by
  rw [graph, C.split]
  let f : C.walk.toSubgraph.coe →g C.walk.toSubgraph.spanningCoe :=
    ⟨Subtype.val, fun {_ _} h ↦ h⟩
  exact (C.walk.toSubgraph_connected ⟨x, C.walk.mem_verts_toSubgraph.mpr hx⟩
    ⟨y, C.walk.mem_verts_toSubgraph.mpr hy⟩).map f

lemma degree (hx : x ∈ C.points) : (C.graph.neighborSet x).ncard = 2 := by
  rw [graph, C.split]
  exact C.cycle.ncard_neighborSet_toSubgraph_eq_two hx

lemma edge_mem (e : C.graph.Adj x y) : x ∈ C.points := by
  rw [graph, C.split] at e
  exact C.walk.mem_verts_toSubgraph.mp (C.walk.toSubgraph.edge_vert e)

lemma old_degree [Fintype V] (v : V) :
    C.old.degree v = if v ∈ C.points then 1 else 0 := by
  rw [← ncard_neighborSet]
  exact C.default_match _

lemma new_degree [Fintype V] (v : V) :
    C.new.degree v = if v ∈ C.points then 1 else 0 := by
  rw [← ncard_neighborSet]
  exact C.alternate_match _

lemma old_support [Finite V] : C.old.support = C.points := C.default_match.support

lemma new_support [Finite V] : C.new.support = C.points := C.alternate_match.support

end Ring

lemma walk_parity (c : V → Bool) (opp : ∀ ⦃x y⦄, Γ.Adj x y → c x ≠ c y)
    (p : Γ.Walk x y) : Even p.length ↔ c x = c y := by
  induction p with
  | nil => simp
  | @cons x z y e p ih =>
    have diff := opp e
    rw [Nat.even_iff, Walk.length_cons]
    rw [Nat.even_iff] at ih
    cases h : c x <;> cases h' : c z <;> cases h'' : c y <;>
      simp [h, h', h''] at diff ih ⊢ <;> omega

variable [Finite V]

theorem ring_of_cycle (c : V → Bool) (opp : ∀ ⦃x y⦄, Γ.Adj x y → c x ≠ c y)
    {p : Γ.Walk x x} (hc : p.IsCycle) :
    ∃ C : Ring Γ, C.points = Short.vertices p := by
  let G := p.toSubgraph.spanningCoe
  have deg (z) (hz : z ∈ Short.vertices p) : (G.neighborSet z).ncard = 2 :=
    hc.ncard_neighborSet_toSubgraph_eq_two hz
  have sub ⦃v w⦄ (e : G.Adj v w) : v ∈ Short.vertices p :=
    p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert e)
  obtain ⟨O, N, eq, apart, old, alt⟩ := split_matchings G _ deg sub c
    (fun _ _ e ↦ opp (p.toSubgraph.spanningCoe_le e))
  exact ⟨⟨x, p, hc, (walk_parity c opp p).mpr rfl, O, N, eq, apart, old, alt⟩, rfl⟩

/-- The short gate lemma, in a patch whose ambient ball may run
outside both the patch and the layer. -/
theorem sparse_ring {U : Set V} {D M : ℕ}
    (c : V → Bool) (opp : ∀ ⦃x y⦄, Γ.Adj x y → c x ≠ c y)
    (d : 8 ≤ D) (deg : ∀ x, (J.neighborSet x).ncard + 1 ≤ D ^ 10)
    (ne : U.Nonempty) (size : U.ncard ≤ M)
    (lo : ∀ x ∈ U, 2 * D ≤ (Γ.neighborSet x ∩ U).ncard) :
    ∃ C : Ring Γ, C.points ⊆ U ∧ C.walk.length ≤ 2 * (Nat.log 2 M + 2) ∧
      Short.Sparse J C.points := by
  obtain ⟨_, _, hc, inside, small, sparse⟩ := Short.cycle d deg ne size lo
  obtain ⟨C, he⟩ := ring_of_cycle c opp hc
  refine ⟨C, he.le.trans inside, ?_, by rw [he]; exact sparse⟩
  rw [← C.size, he]
  exact small

end VTHam.Exits
