import VTHam.Target.Parity
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# The walk represented by a completion

The cycle extraction uses the connected component lemma for a graph made of
cycles. The spanning check is the one in Chvatal.Hamiltonian, strengthened
here to an edge-by-edge equivalence on the original graph.
-/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G P F : SimpleGraph V} {X S : Finset V}

omit [Fintype V] in
lemma hamiltonian_of_spanning_cycle {v : V} {p : G.Walk v v} (h : p.IsCycle)
    (hall : ∀ w, w ∈ p.support) : p.IsHamiltonianCycle := by
  refine ⟨h, h.isPath_tail.isHamiltonian_of_mem fun w => ?_⟩
  rw [Walk.support_tail_of_not_nil _ h.not_nil]
  rcases p.mem_support_iff.mp (hall w) with rfl | hw
  · exact p.end_mem_tail_support h.not_nil
  · exact hw

/-- The cycle has both neighbors of every vertex, so all edges of the
connected 2-regular subgraph occur in the walk. -/
lemma exact_cycle (hf : F ≤ G) (hc : F.Connected) (hd' : ∀ v, (F.neighborSet v).ncard = 2) :
    ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle ∧
      ∀ x y, p.toSubgraph.Adj x y ↔ F.Adj x y := by
  obtain ⟨v⟩ := hc.nonempty
  have hcy : F.IsCycles := fun {_} _ => hd' _
  have hn : (F.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hd']; decide)
  obtain ⟨q,hq,hs⟩ := hcy.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := F.connectedComponentMk v) (v := v) rfl hn
  have hall (w : V) : w ∈ q.support := by
    rw [← q.mem_verts_toSubgraph, hs, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (hc w v)
  have hh := hamiltonian_of_spanning_cycle hq hall
  refine ⟨v, q.mapLe hf, hh.map (f := .ofLE hf) Function.bijective_id, fun x y => ?_⟩
  have hN : q.toSubgraph.neighborSet x = F.neighborSet x := by
    refine Set.eq_of_subset_of_ncard_le (q.toSubgraph.neighborSet_subset x) ?_
    rw [hq.ncard_neighborSet_toSubgraph_eq_two (hall x), hd']
  rw [Walk.adj_toSubgraph_mapLe]
  exact Set.ext_iff.mp hN y

omit [DecidableEq V] in
lemma Completion.support (hc : Completion G X S P F)
    (hs : Supports S P) (hx : Disjoint X S) : (F ⊔ P).support ⊆ {v | v ∉ X} := by
  intro v hv
  obtain ⟨w,hw⟩ := (mem_support _).mp hv
  rcases hw with e | e
  · exact (hc.avoid e).1
  · exact fun hm => Finset.disjoint_left.mp hx hm (hs e).1

lemma Completion.full_degree (hc : Completion G X S P F)
    (hs : Supports S P) (hx : Disjoint X S) (v : {v : V // v ∉ X}) :
    ((F ⊔ P).induce {w | w ∉ X}).degree v = 2 := by
  have hdis : Disjoint F P :=
    SimpleGraph.disjoint_left.mpr fun _ _ e f => hc.external e (hs f)
  rw [degree_induce_of_support_subset (hc.support hs hx), disjoint_degree_add hdis]
  exact hc.degree v v.property

lemma Completion.connected (hc : Completion G X S P F)
    (hs : Supports S P) (hx : Disjoint X S) (hne : ∃ v, v ∉ X) :
    ((F ⊔ P).induce {w | w ∉ X}).Connected := by
  obtain ⟨x,hx'⟩ := hne
  rw [connected_iff]
  refine ⟨?_,⟨⟨x,hx'⟩⟩⟩
  intro a b
  by_cases hab : a = b
  · subst b
    exact .rfl
  obtain ⟨p⟩ := hc.connect a a.property b b.property
  have hnil : ¬p.Nil := Walk.not_nil_of_ne (fun h => hab (Subtype.ext h))
  have hm (w : V) (h : w ∈ p.support) : w ∈ {w | w ∉ X} :=
    hc.support hs hx (mem_support_of_mem_walk_support p hnil h)
  exact ⟨p.induce {w | w ∉ X} hm⟩

/-- Completion gives a walk on precisely the undeleted vertices and realizes
the prescribed induced subgraph, even for prescribed edges outside G. -/
lemma Completion.prescribedCycle (hc : Completion G X S P F)
    (hs : Supports S P) (hx : Disjoint X S) (hne : ∃ v, v ∉ X) :
    PrescribedCycle G X S P := by
  have hsub : (F ⊔ P).induce {w | w ∉ X} ≤ augmented G X P :=
    fun {_ _} e => (sup_le_sup hc.allowed (le_refl P)) e
  obtain ⟨v,p,hp,he⟩ :=
    exact_cycle hsub (hc.connected hs hx hne) (by
      intro a
      rw [ncard_neighborSet]
      exact hc.full_degree hs hx a)
  refine ⟨v,p,hp,fun a b ha hb => ?_⟩
  rw [he]
  change (F.Adj a.val b.val ∨ P.Adj a.val b.val) ↔ P.Adj a.val b.val
  exact ⟨fun h => h.resolve_left (fun e => hc.external e ⟨ha,hb⟩), Or.inr⟩

end VTHam.Target
