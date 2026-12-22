import VTHam.Exits.CyclePacking
import VTHam.Exits.Spokes
import VTHam.Exits.Pairs

/-!
Routes from a last column to the ordinary cycles. Their first edges
are in K, the cross support, and subsequent edges are in Γ. The actual
paths meet the cycles only at their mutually nonadjacent tips.
-/

namespace VTHam.Exits

open SimpleGraph Chvatal
open scoped Classical

variable {V B : Type*} {G Γ J K : SimpleGraph V} {X Z R : Set V} {M b : ℕ}

def lists (K : SimpleGraph V) (X Z : Set V) (i : X) := K.neighborSet i.val ∩ Z

structure Starts (G Γ K : SimpleGraph V) (X Z : Set V) : Prop where
  sub : Γ ≤ G
  cross : K ≤ G
  off : Disjoint X Z
  wide : Routing.Wide (lists K X Z) 50

namespace Starts

theorem of_expansion (sub : Γ ≤ G) (cross : K ≤ G) (off : Disjoint X Z)
    [Finite V] (h : ∀ S ⊆ X, 50 * S.ncard ≤ {y | y ∈ Z ∧ ∃ x ∈ S, K.Adj x y}.ncard) :
    Starts G Γ K X Z := by
  refine ⟨sub, cross, off, ?_⟩
  intro s
  have le := h (Subtype.val '' s) (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at le
  refine le.trans (Set.ncard_le_ncard ?_)
  rintro v ⟨hv, _, ⟨i, hi, rfl⟩, e⟩
  exact ⟨i, hi, e, hv⟩

variable (S : Starts G Γ K X Z)
variable {P : B → Set V} {i : X}

lemma edge (p : Routing.Route Γ R P (lists K X Z i)) : K.Adj i.val p.first := p.listed.1

include S in
lemma fresh (p : Routing.Route Γ R P (lists K X Z i)) (pk : Routing.Packing Z R P b) :
    i.val ∉ p.area := fun h ↦ Set.disjoint_left.mp S.off i.property (p.inside pk h)

include S in
lemma support (p : Routing.Route Γ R P (lists K X Z i)) :
    (p.attach S.sub (S.cross (edge p))).toSubgraph.spanningCoe ≤ K ⊔ Γ := by
  intro x y e
  change (p.attach S.sub (S.cross (edge p))).toSubgraph.Adj x y at e
  rw [Walk.adj_toSubgraph_iff_mem_edges, Routing.Route.edges_attach, List.mem_cons] at e
  rcases e with h | h
  · left
    rw [← SimpleGraph.mem_edgeSet, h]
    exact edge p
  · right
    exact p.path.toSubgraph.spanningCoe_le (Walk.adj_toSubgraph_iff_mem_edges.mpr h)

end Starts

namespace CyclePacking

variable (P : CyclePacking Γ J Z M)

def singletons (i : P.covered) : Set V := {i.val}

theorem singles : Routing.Packing Z P.uncovered P.singletons 1 := by
  refine ⟨le_rfl, fun _ h ↦ h.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Set.singleton_subset_iff.mpr (P.cover i.property)
  · intro x hx
    by_cases h : x ∈ P.covered
    · exact .inr ⟨⟨x, h⟩, rfl⟩
    · exact .inl ⟨hx, h⟩
  · intro i
    exact Set.disjoint_left.mpr (fun x hx (he : x = i.val) ↦ hx.2 (he.symm ▸ i.property))
  · intro i j h
    exact Set.disjoint_left.mpr (fun _ (hi : _ = i.val) (hj : _ = j.val) ↦
      h (Subtype.ext (hi.symm.trans hj)))
  · intro i
    exact (Set.ncard_singleton _).le

theorem conflicts [Finite V] (i : P.covered) :
    ((P.graph.induce P.covered).neighborSet i).ncard ≤ 2 := by
  rw [induced_count]
  exact (Set.ncard_inter_le_ncard_left _ _).trans (P.degree _)

end CyclePacking

structure Ordinary (G K : SimpleGraph V) (X : Set V) (P : CyclePacking Γ J Z M) where
  path : Spokes G X
  outside : Disjoint X Z
  reaches : path.tips ⊆ P.covered
  internal : path.interior ⊆ P.uncovered
  safe : ∀ ⦃x y⦄, P.graph.Adj x y → x ∈ path.tips → y ∉ path.tips
  allowed : path.graph ≤ K ⊔ Γ
  first : ∀ i, K.Adj i.val (path.route i).snd

namespace Ordinary

variable {P : CyclePacking Γ J Z M} (O : Ordinary G K X P)

def free := P.covered \ O.path.tips

def unused := P.uncovered \ O.path.interior

lemma free_end {u v : V} (h : P.graph.Adj u v) : u ∈ O.free ∨ v ∈ O.free := by
  obtain ⟨i, hu, hv⟩ := P.neighbors h
  by_cases t : u ∈ O.path.tips
  · exact .inr ⟨P.point hv, O.safe h t⟩
  · exact .inl ⟨P.point hu, t⟩

lemma free_subset : O.free ⊆ Z := fun _ h ↦ P.cover h.1

lemma unused_subset : O.unused ⊆ Z := fun _ h ↦ h.1.1

lemma used_subset : O.path.used ⊆ X ∪ Z := by
  intro x h
  by_cases e : x ∈ X ∪ O.path.tips
  · exact Set.union_subset_union (Set.Subset.refl _) (O.reaches.trans P.cover) e
  exact .inr (O.internal ⟨h, e⟩).1

end Ordinary

theorem attach_ordinary [Finite V] (P : CyclePacking Γ J Z M) (S : Starts G Γ K X Z)
    (ex : Routing.Expands Γ Z P.uncovered) : Nonempty (Ordinary G K X P) := by
  obtain ⟨q, independent⟩ := Routing.seven P.singles (by decide) ex
    (fun _ _ h ↦ h.2) S.wide _ P.conflicts
  have start (i : X) := S.cross (Starts.edge (q.get i))
  have ends (i : X) : (q.get i).last = (q.get i).block.val := (q.get i).final_mem
  have inc (i : X) : (q.get i).last ∈ P.covered := by
    rw [ends]
    exact (q.get i).block.property
  have sub (i : X) : {v | v ∈ ((q.get i).attach S.sub (start i)).support} ⊆
      insert i.val (q.get i).area := by
    intro v hv
    rw [← (q.get i).attach_area S.sub (start i)]
    exact .inl hv
  have apart := q.attach_disjoint P.singles (a := Subtype.val) Subtype.val_injective
    (fun i h ↦ Set.disjoint_left.mp S.off i.property h)
  let D : Spokes G X :=
    ⟨fun i ↦ (q.get i).last, fun i ↦ (q.get i).attach S.sub (start i),
      fun i ↦ (q.get i).simple_attach S.sub (start i) (S.fresh (q.get i) P.singles),
      fun i he ↦ Set.disjoint_left.mp S.off i.property (he.symm ▸ P.cover (inc i)),
      fun i j ne ↦ (apart ne).mono (sub i) (sub j)⟩
  refine ⟨D, S.off, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact inc i
  · rintro v ⟨⟨i, hv⟩, off⟩
    change v ∈ ((q.get i).attach S.sub (start i)).support at hv
    rw [Routing.Route.support_attach, List.mem_cons] at hv
    rcases hv with h | h
    · exact (off (.inl (h.symm ▸ i.property))).elim
    · exact ((q.get i).before _ h).resolve_left (fun e ↦ off (.inr ⟨i, e.symm⟩))
  · rintro _ _ h ⟨i, rfl⟩ ⟨j, rfl⟩
    change P.graph.Adj (q.get i).last (q.get j).last at h
    rw [ends, ends] at h
    exact independent i j h
  · exact iSup_le fun i ↦ S.support (q.get i)
  · intro i
    change K.Adj i.val ((q.get i).attach S.sub (start i)).snd
    rw [Routing.Route.attach, Walk.snd_cons]
    exact Starts.edge (q.get i)

end VTHam.Exits
