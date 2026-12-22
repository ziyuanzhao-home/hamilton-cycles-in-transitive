import VTHam.Join.Copies
import VTHam.Layers.Adjoin

/-!
# Projecting the matching on labelled copies

The ordinary column vertices occur once. Each outside copy attaches
directly to a column vertex. After identifying equal outside labels their
degrees add, since two matched copies have distinct neighbours.
-/

noncomputable section

namespace VTHam.Join.Cancel

open SimpleGraph
open VTHam.Layers.Hall
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E]
    {G F : SimpleGraph V} {U : Set V} {a : E → V}

/-- All edges of the physical matching lie in the specified host, and
outside vertices may have arbitrary multiplicity. -/
structure Realized (G : SimpleGraph V) (U : Set V) (d : V → ℤ) (F : SimpleGraph V) : Prop where
  allowed : F ≤ G
  contact : ∀ ⦃x y⦄, F.Adj x y → x ∈ U ∨ y ∈ U
  degree : ∀ v, valency F v = mass U v + d v

theorem realize {H : SimpleGraph U} {L : E → U → Prop}
    (outside : ∀ i, a i ∉ U)
    (internal : ∀ ⦃u v⦄, H.Adj u v → G.Adj u.val v.val)
    (legal : ∀ i u, L i u → G.Adj (a i) u.val)
    (matching : ∃ m : (adjoin H L).Subgraph, m.IsPerfectMatching) :
    ∃ F, Realized G U (copies a) F := by
  obtain ⟨m,hm⟩ := matching
  have hu := Subgraph.isPerfectMatching_iff.mp hm
  choose mate hm' using (fun i => (hu i).exists)
  have unique (x y : U ⊕ E) (h : m.Adj x y) : mate x = y := (hu x).unique (hm' x) h
  have inv : Function.Involutive mate := fun i => unique _ _ (hm' i).symm
  let f : U ⊕ E → V := Sum.elim Subtype.val a
  let F := m.spanningCoe.map f
  have atEdge : ∀ ⦃x y⦄, m.Adj x y → G.Adj (f x) (f y) ∧ (f x ∈ U ∨ f y ∈ U) := by
    rintro (x|x) (y|y) h
    · exact ⟨internal h.adj_sub,.inl x.property⟩
    · exact ⟨(legal y x h.adj_sub).symm,.inl x.property⟩
    · exact ⟨legal x y h.adj_sub,.inr y.property⟩
    · exact False.elim h.adj_sub
  have only : ∀ ⦃x y⦄, f x ∈ U → f x = f y → x = y := by
    rintro (x|x) (y|y) hx he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (outside y (show f (.inr y) ∈ U from he ▸ hx)).elim
    · exact (outside x hx).elim
    · exact (outside x hx).elim
  have neighbor (v : V) :
      (F.neighborSet v).ncard = {x | f x = v}.ncard := by
    let S := {x | f x = v}
    have eq : F.neighborSet v = (f ∘ mate) '' S := by
      ext w
      constructor
      · rintro ⟨_,x,y,hx,he,rfl⟩
        exact ⟨x,he,congrArg f (unique x y hx)⟩
      · rintro ⟨x,hx,rfl⟩
        have hv : f x = v := hx
        rw [← hv]
        exact map_adj_apply' (G := m.spanningCoe) (hm' x) (atEdge (hm' x)).1.ne
    have inj : Set.InjOn (f ∘ mate) S := by
      intro x hx y hy he
      rcases (atEdge (hm' x)).2 with h | h
      · exact only h ((show f x = v from hx).trans (show f y = v from hy).symm)
      · exact inv.injective (only h he)
    rw [eq]
    exact le_antisymm Set.ncard_image_le
      (Set.ncard_le_ncard_of_injOn (f ∘ mate) (fun x hx => ⟨x,hx,rfl⟩) inj)
  refine ⟨F,?_,?_,?_⟩
  · rintro _ _ ⟨_,x,y,h,rfl,rfl⟩
    exact (atEdge h).1
  · rintro _ _ ⟨_,x,y,h,rfl,rfl⟩
    exact (atEdge h).2
  · intro v
    rw [valency,neighbor,← copies_card]
    change copies (Sum.elim (fun x : U => x.val) a) v = _
    rw [copies_sum,copies_subtype]

omit [Fintype V] in
lemma Realized.exposed {d : V → ℤ} (h : Realized G U d F) {x : V}
    (hx : x ∉ U) (hd : 0 < d x) : ∃ y ∈ U, F.Adj x y := by
  have hh := h.degree x
  have hn : (F.neighborSet x).Nonempty := by
    by_contra he
    have h0 := Set.not_nonempty_iff_eq_empty.mp he
    simp [valency,mass,hx,h0] at hh
    omega
  obtain ⟨y,hy⟩ := hn
  exact ⟨y,(h.contact hy).resolve_left hx,hy⟩

end VTHam.Join.Cancel
