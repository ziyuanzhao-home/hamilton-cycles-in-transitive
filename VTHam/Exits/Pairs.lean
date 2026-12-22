import VTHam.Exits.Phases
import VTHam.Routing.Seven
import VTHam.Routing.Attach

/-!
A default pair is an unordered block. Contracting the default pairs
leaves a simple graph of degree at most two, even for a four-cycle
where the same two blocks see each other twice.
-/

namespace VTHam.Exits

open SimpleGraph
open scoped Classical

variable {V : Type*} {H L : SimpleGraph V} {Z S : Set V} {x y : V}

abbrev OldPair (H : SimpleGraph V) := {B : Set V // ∃ x y, H.Adj x y ∧ B = {x,y}}

namespace OldPair

def ofAdj (e : H.Adj x y) : OldPair H := ⟨{x,y}, x, y, e, rfl⟩

lemma size (p : OldPair H) : p.val.ncard = 2 := by
  obtain ⟨x, y, e, eq⟩ := p.property
  rw [eq]
  exact Set.ncard_pair e.ne

lemma other (p : OldPair H) (hx : x ∈ p.val) :
    ∃ y, H.Adj x y ∧ p.val = {x,y} := by
  obtain ⟨u, v, e, eq⟩ := p.property
  rw [eq] at hx ⊢
  rcases hx with h | h
  · subst x
    exact ⟨_, e, rfl⟩
  · change x = v at h
    subst x
    exact ⟨_, e.symm, Set.pair_comm _ _⟩

lemma between (p : OldPair H) (hx : x ∈ p.val) (hy : y ∈ p.val) (ne : x ≠ y) :
    H.Adj x y := by
  obtain ⟨v, e, eq⟩ := other p hx
  rw [eq] at hy
  have h : y = v := (show y = x ∨ y = v from hy).resolve_left ne.symm
  exact h.symm ▸ e

def conflict (H L : SimpleGraph V) : SimpleGraph (OldPair H) where
  Adj p q := p ≠ q ∧ ∃ x ∈ p.val, ∃ y ∈ q.val, L.Adj x y
  symm := ⟨by
    rintro _ _ ⟨ne, x, hx, y, hy, e⟩
    exact ⟨Ne.symm ne, y, hy, x, hx, e.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma no_edge (dis : Disjoint H L) {p q : OldPair H}
    (h : ¬(conflict H L).Adj p q) (hx : x ∈ p.val) (hy : y ∈ q.val) : ¬L.Adj x y := by
  intro e
  by_cases eq : p = q
  · subst q
    exact SimpleGraph.disjoint_left.mp dis x y (between p hx hy e.ne) e
  exact h ⟨eq, x, hx, y, hy, e⟩

variable [Finite V]

lemma exact_pair (h : MatchingOn H S) {p : OldPair H} (hx : x ∈ p.val) (e : H.Adj x y) :
    p.val = {x,y} := by
  obtain ⟨z, f, eq⟩ := other p hx
  rw [h.once f e] at eq
  exact eq

lemma eq_of_shared (h : MatchingOn H S) {p q : OldPair H} (hx : x ∈ p.val)
    (hy : x ∈ q.val) : p = q := by
  obtain ⟨z, f, eq⟩ := other p hx
  exact Subtype.ext (eq.trans (exact_pair h hy f).symm)

lemma apart (h : MatchingOn H S) : Pairwise (fun p q : OldPair H ↦ Disjoint p.val q.val) :=
  fun _ _ ne ↦ Set.disjoint_left.mpr fun _ hx hy ↦ ne (eq_of_shared h hx hy)

lemma inside (h : MatchingOn H S) (p : OldPair H) : p.val ⊆ S := by
  intro u hu
  obtain ⟨_, e, _⟩ := other p hu
  exact h.inside e

theorem degree (old : MatchingOn H S) (alt : MatchingOn L S) (p : OldPair H) :
    ((conflict H L).neighborSet p).ncard ≤ 2 := by
  let R := (conflict H L).neighborSet p
  have link (q : R) : ∃ x ∈ p.val, ∃ y ∈ q.val.val, L.Adj x y := q.property.2
  choose f hf g hg e using link
  have inj : Function.Injective f := by
    intro q q' eq
    have h : g q = g q' := alt.once (e q) (eq.symm ▸ e q')
    exact Subtype.ext (eq_of_shared old (hg q) (h.symm ▸ hg q'))
  have sub : Set.range f ⊆ p.val := by
    rintro _ ⟨q, rfl⟩
    exact hf q
  have le := (Set.ncard_le_ncard sub).trans (size p).le
  rw [Set.ncard_range_of_injective inj] at le
  exact le

theorem packing (old : MatchingOn H S) (sub : S ⊆ Z) :
    Routing.Packing Z (Z \ S) (fun p : OldPair H ↦ p.val) 2 := by
  refine ⟨by decide, fun _ h ↦ h.1, fun p ↦ (inside old p).trans sub, ?_, ?_,
    apart old, fun p ↦ (size p).le⟩
  · intro x hx
    by_cases hs : x ∈ S
    · obtain ⟨y, e, _⟩ := old.unique hs
      exact .inr ⟨ofAdj e, .inl rfl⟩
    · exact .inl ⟨hx, hs⟩
  · exact fun p ↦ Set.disjoint_left.mpr fun _ hu hp ↦ hu.2 (inside old p hp)

end OldPair
end VTHam.Exits
