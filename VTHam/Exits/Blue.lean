import Chvatal.Access.Prepared

/-!
Degrees before absorbing the unused part of the reserve. This is the
local degree count in the CFS switch assembly, with the accesses
still open at the roots. No completion or root-pairing is assumed.
-/

namespace VTHam.Exits.Blue

open SimpleGraph Chvatal Chvatal.Access Chvatal.SwitchPath
open scoped Classical

variable {V I : Type*} {G : SimpleGraph V} {r : I → V} {E : Set V}
  (M : Prepared G r E) (s : I → Bool)

/-- The two selected paths of each switch. -/
def inner (k : I × Bool) : SwitchPath G := (M.item k.1).switch.pair (s k.1) k.2

/-- The root itself is not in the switch, so each access is a genuine edge path. -/
def tap (i : I) : SwitchPath G where
  src := r i
  dst := (M.item i).switch.a
  walk := (M.item i).access
  simple := (M.item i).simple
  ne := M.access_free i

/-- Root paths and exit-to-exit paths, with no pairing of the roots yet. -/
def outer : I ⊕ M.exits.paths → SwitchPath G := Sum.elim (tap M) Subtype.val

def graph : SimpleGraph V := unionGraph (inner M s) ⊔ unionGraph (outer M)

def contacts (x : V) : Prop := ∃ i, x ∈ (M.item i).switch.vertices

lemma inner_vertices (x : V) : (∃ k, x ∈ (inner M s k).vertices) ↔ contacts M x := by
  constructor
  · rintro ⟨⟨i, b⟩, h⟩
    exact ⟨i, ((M.item i).switch.pair_vertices _ _).mp ⟨b, h⟩⟩
  · rintro ⟨i, h⟩
    obtain ⟨b, hb⟩ := ((M.item i).switch.pair_vertices (s i) _).mpr h
    exact ⟨(i,b), hb⟩

lemma inner_ends (x : V) :
    (∃ k, x ∈ (inner M s k).ends) ↔ ∃ i, x ∈ (M.item i).switch.terminals := by
  constructor
  · rintro ⟨⟨i, b⟩, h⟩
    exact ⟨i, ((M.item i).switch.pair_ends _ _).mp ⟨b, h⟩⟩
  · rintro ⟨i, h⟩
    obtain ⟨b, hb⟩ := ((M.item i).switch.pair_ends (s i) _).mpr h
    exact ⟨(i,b), hb⟩

lemma inner_sep : Separated (inner M s) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ hn
  by_cases eq : i = j
  · subst j
    exact (M.item i).switch.pair_separated (s i) (show b ≠ c from fun h ↦ hn (by rw [h]))
  · refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
    exact Set.disjoint_left.mp (M.apart eq)
      (.inl (((M.item i).switch.pair_vertices (s i) x).mp ⟨b, hx⟩))
      (.inl (((M.item j).switch.pair_vertices (s j) x).mp ⟨c, hy⟩))

lemma outer_sep : Separated (outer M) := by
  rintro (i | a) (j | b) hn
  · have h : i ≠ j := fun he ↦ hn (congrArg Sum.inl he)
    exact (M.apart h).mono Set.subset_union_right Set.subset_union_right
  · exact Set.disjoint_left.mpr fun _ hx hy ↦ M.off_access b.property hy i hx
  · exact Set.disjoint_left.mpr fun _ hx hy ↦ M.off_access a.property hx j hy
  · exact M.exits.bundle.disjoint a.property b.property (fun he ↦ hn (congrArg Sum.inr
      (Subtype.ext he)))

lemma outer_ends (x : V) :
    (∃ j, x ∈ (outer M j).ends) ↔ x ∈ Set.range r ∨ ∃ k, x ∈ (inner M s k).ends := by
  rw [inner_ends]
  constructor
  · rintro ⟨i | a, h⟩
    · rcases h with h | h
      · exact .inl ⟨i, h.symm⟩
      · exact .inr ⟨i, .inl h⟩
    · have hx : x ∈ pairedEnds M.exits.paths := ⟨a.val, a.property, h⟩
      rw [M.exits.all] at hx
      obtain ⟨i, hi⟩ := hx
      exact .inr ⟨i, .inr hi⟩
  · rintro (⟨i, rfl⟩ | ⟨i, h | h⟩)
    · exact ⟨.inl i, .inl rfl⟩
    · exact ⟨.inl i, .inr h⟩
    · have hx : x ∈ pairedEnds M.exits.paths := by rw [M.exits.all]; exact ⟨i, h⟩
      obtain ⟨p, hp, he⟩ := hx
      exact ⟨.inr ⟨p, hp⟩, he⟩

lemma root_off {x : V} (h : x ∈ Set.range r) : ¬ contacts M x := by
  obtain ⟨i, rfl⟩ := h
  rintro ⟨j, hj⟩
  have e := M.unique (M.item i).start_mem (.inl hj : r i ∈ (M.item j).vertices)
  subst j
  exact M.proper i hj

lemma on_tap {x : V} (i : I) (h : x ∈ (tap M i).vertices) (hx : contacts M x) :
    x = (M.item i).switch.a := by
  obtain ⟨j, hj⟩ := hx
  have e := M.unique (.inr h : x ∈ (M.item i).vertices) (.inl hj : x ∈ (M.item j).vertices)
  subst j
  exact (M.item i).meets x h hj

lemma on_outer {x : V} (j : I ⊕ M.exits.paths)
    (h : x ∈ (outer M j).vertices) (hx : contacts M x) : x ∈ (outer M j).ends := by
  rcases j with i | a
  · exact .inr (on_tap M i h hx)
  · obtain ⟨i, hi⟩ := hx
    exact (M.on_exit a.property h (.inl hi : x ∈ (M.item i).vertices)).1

lemma disjoint (x : V) :
    Disjoint ((unionGraph (inner M s)).neighborSet x) ((unionGraph (outer M)).neighborSet x) := by
  refine Set.disjoint_left.mpr fun y hi ho ↦ ?_
  obtain ⟨k, hk⟩ := iSup_adj.mp hi
  obtain ⟨j, hj⟩ := iSup_adj.mp ho
  have hx := (inner_vertices M s x).mp ⟨k, (inner M s k).vertex_of_adj hk⟩
  have hy := (inner_vertices M s y).mp ⟨k, (inner M s k).vertex_of_adj hk.symm⟩
  have h₁ := (outer M j).vertex_of_adj hj
  have h₂ := (outer M j).vertex_of_adj hj.symm
  rcases j with i | a
  · exact hj.ne ((on_tap M i h₁ hx).trans (on_tap M i h₂ hy).symm)
  · exact a.val.not_adj_ends (M.exits.bundle.long _ a.property)
      (on_outer M (.inr a) h₁ hx) (on_outer M (.inr a) h₂ hy) hj

lemma coverage (x : V) :
    x ∈ M.remaining ↔ (¬∃ k, x ∈ (inner M s k).vertices) ∧
      ¬∃ j, x ∈ (outer M j).vertices := by
  rw [inner_vertices]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact h.1 ⟨i, .inl hi⟩
    · rintro ⟨i | p, hp⟩
      · exact h.1 ⟨i, .inr hp⟩
      · exact h.2 ⟨p.val, p.property, hp⟩
  · rintro ⟨hi, ho⟩
    constructor
    · rintro ⟨i, h | h⟩
      · exact hi ⟨i, h⟩
      · exact ho ⟨.inl i, h⟩
    · rintro ⟨p, hp, hx⟩
      exact ho ⟨.inr ⟨p, hp⟩, hx⟩


lemma graph_le : graph M s ≤ G := sup_le (unionGraph_le _) (unionGraph_le _)

/-- A more precise accounting, when the three ingredients have
separate support graphs inside the host. -/
lemma graph_le_supports {H A J : SimpleGraph V}
    (sw : ∀ i b, ((M.item i).switch.pair (s i) b).graph ≤ H)
    (acc : ∀ i, (M.item i).access.toSubgraph.spanningCoe ≤ A)
    (ex : ∀ p ∈ M.exits.paths, p.graph ≤ J) : graph M s ≤ H ⊔ A ⊔ J := by
  apply sup_le
  · exact iSup_le fun k ↦ le_sup_of_le_left (le_sup_of_le_left (sw k.1 k.2))
  · apply iSup_le
    rintro (i | a)
    · exact le_sup_of_le_left (le_sup_of_le_right (acc i))
    · exact le_sup_of_le_right (ex _ a.property)

/-- Open roots have degree one, unused vertices have degree zero,
and all other vertices have degree two. -/
theorem degree [Finite V] (x : V) :
    ((graph M s).neighborSet x).ncard =
      if x ∈ Set.range r then 1 else if x ∈ M.remaining then 0 else 2 := by
  rw [graph, neighborSet_sup, Set.ncard_union_eq (disjoint M s x)]
  by_cases root : x ∈ Set.range r
  · have hi := mt (inner_vertices M s x).mp (root_off M root)
    have he := (outer_ends M s x).mpr (.inl root)
    rw [ite_eq_left root, degree_outside hi, (outer_sep M).degree_end he]
  rw [ite_eq_right root]
  by_cases rest : x ∈ M.remaining
  · obtain ⟨hi, ho⟩ := (coverage M s x).mp rest
    rw [ite_eq_left rest, degree_outside hi, degree_outside ho]
  rw [ite_eq_right rest]
  by_cases hend : ∃ j, x ∈ (outer M j).ends
  · have he := ((outer_ends M s x).mp hend).resolve_left root
    rw [(inner_sep M s).degree_end he, (outer_sep M).degree_end hend]
  have hn : ¬∃ k, x ∈ (inner M s k).ends :=
    fun he ↦ hend ((outer_ends M s x).mpr (.inr he))
  by_cases inSw : ∃ k, x ∈ (inner M s k).vertices
  · have out : ¬∃ j, x ∈ (outer M j).vertices := by
      rintro ⟨j, hj⟩
      exact hend ⟨j, on_outer M j hj ((inner_vertices M s x).mp inSw)⟩
    rw [(inner_sep M s).degree_internal inSw hn, degree_outside out]
  · have out : ∃ j, x ∈ (outer M j).vertices := by
      by_contra h
      exact rest ((coverage M s x).mpr ⟨inSw, h⟩)
    rw [degree_outside inSw, (outer_sep M).degree_internal out hend]

lemma root_degree [Finite V] (i : I) :
    ((graph M s).neighborSet (r i)).ncard = 1 := by
  rw [degree, ite_eq_left (Set.mem_range_self i)]

include M in
lemma root_injective : Function.Injective r := by
  intro i j he
  exact M.unique (M.item i).start_mem (he.symm ▸ (M.item j).start_mem)

/-- Nothing in a packet that is left unused by the selected access
and switch is charged as an occupied vertex. -/
lemma released {Z : Set V} (hZ : Disjoint Z E) {x : V} (hx : x ∈ Z)
    (free : ∀ i, x ∉ (M.item i).vertices) : x ∈ M.remaining := by
  refine ⟨fun ⟨i, hi⟩ ↦ free i hi, ?_⟩
  rintro ⟨p, hp, hv⟩
  by_cases he : x ∈ p.ends
  · have h : x ∈ pairedEnds M.exits.paths := ⟨p, hp, he⟩
    rw [M.exits.all] at h
    obtain ⟨i, hi⟩ := h
    exact free i (.inl ((M.item i).switch.exits_subset hi))
  exact Set.disjoint_left.mp hZ hx (M.exits.bundle.internal p hp x hv he)

end VTHam.Exits.Blue
