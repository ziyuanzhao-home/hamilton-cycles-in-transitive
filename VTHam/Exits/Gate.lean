import VTHam.Exits.Ordinary

/-!
Each free vertex in the second family traverses an entire default
pair. Its two ends are the hit and the tip. All such pairs are mutually
nonconsecutive in their cyclic order, including on four-cycles.
-/

namespace VTHam.Exits

open SimpleGraph Chvatal
open scoped Classical

variable {V : Type*} {G Γ J K : SimpleGraph V} {X Z : Set V} {M : ℕ}

structure Gate (G K : SimpleGraph V) (X : Set V) (P : CyclePacking Γ J Z M) where
  path : Spokes G X
  hit : X → V
  outside : Disjoint X Z
  pair : ∀ i, P.old.Adj (hit i) (path.tip i)
  crossed : ∀ i, (path.path i).graph.Adj (hit i) (path.tip i)
  last : ∀ i, (path.route i).penultimate = hit i
  inside : ∀ i, (path.path i).vertices ⊆ insert i.val (P.uncovered ∪ {hit i, path.tip i})
  safe : ∀ ⦃x y⦄, P.new.Adj x y → x ∈ Set.range hit ∪ path.tips → y ∉ Set.range hit ∪ path.tips
  allowed : path.graph ≤ K ⊔ Γ
  first : ∀ i, K.Adj i.val (path.route i).snd

theorem attach_gates [Finite V] (P : CyclePacking Γ J Z M) (S : Starts G Γ K X Z)
    (ex : Routing.Expands Γ Z P.uncovered) : Nonempty (Gate G K X P) := by
  let pk := OldPair.packing P.default_match P.cover
  obtain ⟨q, independent⟩ := Routing.seven pk (by decide) ex
    (fun _ _ h ↦ h.2) S.wide _ (OldPair.degree P.default_match P.alternate_match)
  let hit (i : X) := (q.get i).last
  let block (i : X) := (q.get i).block
  have hits (i) : hit i ∈ (block i).val := (q.get i).final_mem
  choose tip paired eq using fun i ↦ OldPair.other (block i) (hits i)
  have dest (i) : tip i ∈ (block i).val := by rw [eq]; exact .inr rfl
  have outside (i : X) (v : V) (hv : v ∈ (block i).val) : i.val ≠ v :=
    fun e ↦ Set.disjoint_left.mp S.off i.property
      (e.symm ▸ pk.inside (block i) hv)
  have start (i : X) := S.cross (Starts.edge (q.get i))
  have edge (i : X) : Γ.Adj (hit i) (tip i) := P.selected_le _ (paired i)
  let route (i : X) := ((q.get i).attach S.sub (start i)).concat (S.sub (edge i))
  have sub (i : X) : {v | v ∈ (route i).support} ⊆ insert i.val (q.get i).area :=
    (q.get i).pass_inside S.sub (start i) (dest i) (edge i)
  have apart := q.attach_disjoint pk (a := Subtype.val) Subtype.val_injective
    (fun i h ↦ Set.disjoint_left.mp S.off i.property h)
  let D : Spokes G X :=
    ⟨tip, route, fun i ↦ (q.get i).pass_pair S.sub (start i) pk (S.fresh (q.get i) pk)
      (dest i) (edge i), fun i ↦ outside i _ (dest i),
      fun i j ne ↦ (apart ne).mono (sub i) (sub j)⟩
  have reach {v : V} (h : v ∈ Set.range hit ∪ D.tips) : ∃ i, v ∈ (block i).val := by
    rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, hits i⟩
    · exact ⟨i, dest i⟩
  refine ⟨D, hit, S.off, paired, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change (route i).toSubgraph.Adj (hit i) (tip i)
    rw [Walk.adj_toSubgraph_iff_mem_edges]
    simp [route, Walk.edges_concat, hit]
  · exact fun i ↦ Walk.penultimate_concat _ _
  · intro i v hv
    rcases sub i hv with h | h | h
    · exact .inl h
    · rcases (q.get i).before v h with he | hr
      · exact .inr (.inr (.inl he))
      · exact .inr (.inl hr)
    · have he : v ∈ (block i).val := h
      rw [eq] at he
      exact .inr (.inr he)
  · intro x y e hx hy
    obtain ⟨i, hi⟩ := reach hx
    obtain ⟨j, hj⟩ := reach hy
    exact OldPair.no_edge P.state_disjoint (independent i j) hi hj e
  · apply iSup_le
    intro i x y h
    change (route i).toSubgraph.Adj x y at h
    unfold route at h
    rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_concat,
      List.concat_eq_append, List.mem_append, List.mem_singleton] at h
    rcases h with e | e
    · exact S.support (q.get i) (Walk.adj_toSubgraph_iff_mem_edges.mpr e)
    · right
      rw [← SimpleGraph.mem_edgeSet, e]
      exact edge _
  · intro i
    change K.Adj i.val (route i).snd
    have len : 1 ≤ ((q.get i).attach S.sub (start i)).length := by simp [Routing.Route.attach]
    unfold route
    rw [Walk.snd, Short.old_vert _ len]
    change K.Adj i.val ((q.get i).attach S.sub (start i)).snd
    rw [Routing.Route.attach, Walk.snd_cons]
    exact Starts.edge (q.get i)

end VTHam.Exits
