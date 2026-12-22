import VTHam.Target.Projection
import VTHam.Target.Balance

/-! # Connectivity, transitivity and degrees in the bipartite double cover -/

noncomputable section

namespace VTHam.Target

open SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

private lemma propagate {r : V} (hc : G.Connected) (P : V → Prop) (hr : P r)
    (he : ∀ ⦃x y⦄, G.Adj x y → P x → P y) (v : V) : P v := by
  have h := hc.preconnected r v
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hr
  | tail _ ha ih => exact he ha ih

/-- If every vertex had just one reachable copy, the copy labels would
give a bipartition. A vertex with both copies reachable propagates both. -/
theorem connected_double (hc : G.Connected) (hn : ¬ G.IsBipartite) :
    G.bipartiteDoubleCover.Connected := by
  obtain ⟨r⟩ := hc.nonempty
  let H := G.bipartiteDoubleCover
  let L (v : V) := H.Reachable (.inl r) (.inl v)
  let R (v : V) := H.Reachable (.inl r) (.inr v)
  have lr {x y} (e : G.Adj x y) (h : L x) : R y :=
    Reachable.trans h (Adj.reachable (show H.Adj (.inl x) (.inr y) from e))
  have rl {x y} (e : G.Adj x y) (h : R x) : L y :=
    Reachable.trans h (Adj.reachable (show H.Adj (.inr x) (.inl y) from e))
  have one : ∀ v, L v ∨ R v :=
    propagate hc _ (r := r) (Or.inl Reachable.rfl) fun _ _ e h =>
      Or.symm (h.imp (lr e) (rl e))
  have hex : ∃ v, L v ∧ R v := by
    by_contra! ha
    apply hn
    refine bipartite_iff_properSides.mpr ⟨fun v => decide (L v),?_⟩
    intro x y e h
    have hh : L x ↔ L y := by simpa using congrArg (fun i => i = true) h
    rcases one x with hx | hx
    · exact ha y (hh.mp hx) (lr e hx)
    · exact ha x (hh.mpr (rl e hx)) hx
  obtain ⟨v,hv⟩ := hex
  have all : ∀ w, L w ∧ R w :=
    propagate hc _ (r := v) hv fun _ _ e h => ⟨rl e h.2, lr e h.1⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨.inl r,?_⟩
  rintro (w | w)
  · exact (all w).1
  · exact (all w).2

def doubleIso (f : G ≃g G) : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover where
  toEquiv := Equiv.sumCongr f.toEquiv f.toEquiv
  map_rel_iff' := by
    rintro (x | x) (y | y) <;> first | rfl | exact f.map_rel_iff

def doubleSwap (G : SimpleGraph V) : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover where
  toEquiv := Equiv.sumComm V V
  map_rel_iff' := by
    rintro (x | x) (y | y) <;> rfl

theorem transitive_double (ht : ∀ u v : V, ∃ f : G ≃g G, f u = v) :
    ∀ x y : V ⊕ V, ∃ f : G.bipartiteDoubleCover ≃g G.bipartiteDoubleCover, f x = y := by
  rintro (x | x) (y | y) <;> obtain ⟨f,h⟩ := ht x y
  · exact ⟨doubleIso f, congrArg Sum.inl h⟩
  · exact ⟨(doubleIso f).trans (doubleSwap G), congrArg Sum.inr h⟩
  · exact ⟨(doubleIso f).trans (doubleSwap G), congrArg Sum.inl h⟩
  · exact ⟨doubleIso f, congrArg Sum.inr h⟩

theorem regular_double [Fintype V] {d : ℕ} (hd : ∀ x, G.degree x = d) :
    ∀ x, G.bipartiteDoubleCover.degree x = d := by
  have left (v : V) : G.bipartiteDoubleCover.degree (.inl v) = d := by
    let e : G.neighborSet v → G.bipartiteDoubleCover.neighborSet (.inl v) :=
      fun w => ⟨Sum.inr w.val,w.property⟩
    have bij : Function.Bijective e := by
      constructor
      · exact fun a b h => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
      · rintro ⟨w,hw⟩
        cases w with
        | inl a => exact False.elim hw
        | inr a => exact ⟨⟨a,hw⟩,rfl⟩
    rw [← (G.card_neighborSet_eq_degree v).trans (hd v)]
    exact (G.bipartiteDoubleCover.card_neighborSet_eq_degree _).symm.trans
      (Fintype.card_congr (Equiv.ofBijective e bij).symm)
  rintro (v|v)
  · exact left v
  exact ((doubleSwap G).degree_eq (Sum.inl v)).trans (left v)

end VTHam.Target
