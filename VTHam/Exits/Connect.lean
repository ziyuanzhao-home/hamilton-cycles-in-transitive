import VTHam.Exits.Fifteen
import VTHam.Exits.Consecutive
import VTHam.Exits.Entry
import VTHam.Exits.Rewire
import VTHam.Exits.Bounds

/-!
Single public interface for selected Hall routes, the fifteen sets of
path layers and the resultant blue graph. The entries and their
packets can be selected before taking any of the tree matchings.
-/

namespace VTHam.Exits

open SimpleGraph Chvatal Chvatal.Access
open scoped Classical

variable {V I : Type*} {G H : SimpleGraph V} {Z E : Set V} {t : ℕ}
  {r : I → V} (e : ∀ i, Entry G H (r i))

/-- Combined area of actual switches, their access routes and the
selected exit paths. This excludes every point released for table B. -/
def occupied (M : Prepared G r E) := M.remainingᶜ

def routeGraph : SimpleGraph V := ⨆ i, (e i).route.toSubgraph.spanningCoe

structure Wired (P : Fifteen G Z E t) (M : Prepared G r E) : Prop where
  keep : ∀ i, (e i).Retains (M.item i)
  billed : ∀ p ∈ M.exits.paths,
    p.graph ≤ P.allowed (ExitLists.allExits fun i ↦ (M.item i).switch)

namespace Fifteen

variable [Finite V] [Finite I] [Nonempty I]

/-- All selected routes are disjoint even after adjoining their packets.
Each retains its prescribed initial path, and all new access edges
belong to H. The only selected Z vertices on the exit paths are exits. -/
theorem wire (P : Fifteen G Z E t) (ht : 0 < t) (h : H ≤ G)
    (apart : Pairwise fun i j ↦ Disjoint (e i).area (e j).area)
    (avoid : ∀ i, Disjoint (e i).area E)
    (inside : ∀ i, (e i).packet.vertices ⊆ Z) (even : Even (Nat.card I)) :
    ∃ M : Prepared G r E, Wired e P M := by
  choose A ha using fun i ↦ (e i).retain h
  obtain ⟨M, eq, hm⟩ := P.prepared ht A
    (fun i j hn ↦ (apart hn).mono (ha i).inside (ha j).inside)
    (fun i ↦ (ha i).proper)
    (fun i ↦ (avoid i).mono_left (ha i).inside)
    (fun i ↦ (ha i).switch.trans (inside i)) even
  refine ⟨M, ?_, ?_⟩
  · intro i
    rw [eq]
    exact ha i
  · intro p hp
    rw [eq]
    exact hm p hp

end Fifteen

namespace Wired

variable {e} {P : Fifteen G Z E t} {M : Prepared G r E} (w : Wired e P M)

include w in
lemma blue_supports (s : I → Bool) :
    Blue.graph M s ≤ H ⊔ (routeGraph e ⊔ H) ⊔
      P.allowed (ExitLists.allExits fun i ↦ (M.item i).switch) := by
  refine Blue.graph_le_supports M s (fun i b ↦ (w.keep i).internal _ b) ?_ w.billed
  intro i
  exact (w.keep i).access.trans (sup_le_sup (le_iSup
    (fun j ↦ (e j).route.toSubgraph.spanningCoe) i) le_rfl)

include w in
lemma first_prescribed [Finite V] (s : I → Bool) (i : I)
    (hn : ¬(e i).route.Nil) : Blue.first M i = (e i).route.snd := by
  apply (Blue.graph_root M s i _).mp
  exact .inr (SwitchPath.le_unionGraph (Blue.outer M) (.inl i)
    ((w.keep i).old ((e i).route.toSubgraph_adj_snd hn)))

include w in
lemma reserve (x : V) (hx : x ∈ occupied M) : x ∈ E ∨ ∃ i, x ∈ (e i).area := by
  by_cases h : ∃ i, x ∈ (M.item i).vertices
  · obtain ⟨i, hi⟩ := h
    exact .inr ⟨i, (w.keep i).inside hi⟩
  have ex : ∃ p ∈ M.exits.paths, x ∈ p.vertices := by
    by_contra no
    exact hx ⟨h, no⟩
  obtain ⟨p, hp, hv⟩ := ex
  have he : x ∉ p.ends := by
    intro he
    have h' : x ∈ pairedEnds M.exits.paths := ⟨p, hp, he⟩
    rw [M.exits.all] at h'
    obtain ⟨i, hi⟩ := h'
    exact h ⟨i, .inl ((M.item i).switch.exits_subset hi)⟩
  exact .inl (M.exits.bundle.internal _ hp _ hv he)

end Wired
end VTHam.Exits
