import VTHam.Exits.Gate

/-!
Identifying the pairs traversed by B. Every default edge belongs to
exactly one family. A flipped edge can have at most one endpoint on any
of the extension paths, counted over all paths together.
-/

namespace VTHam.Exits

open SimpleGraph
open scoped Classical

variable {V : Type*} {G Γ J K H : SimpleGraph V} {X Z U : Set V} {M : ℕ} {x y : V}

def within (H : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

lemma MatchingOn.within [Finite V] (h : MatchingOn H U) (S : Set V)
    (sub : S ⊆ U) (stable : ∀ ⦃x y⦄, H.Adj x y → x ∈ S → y ∈ S) :
    MatchingOn (Exits.within H S) S := by
  intro x
  split
  next hx =>
    have eq : ((Exits.within H S).neighborSet x) = H.neighborSet x := by
      ext y
      exact ⟨fun e ↦ e.1, fun e ↦ ⟨e, hx, stable e hx⟩⟩
    rw [eq, h, ite_eq_left (sub hx)]
  next hx =>
    rw [Set.ncard_eq_zero]
    exact Set.eq_empty_of_forall_notMem fun _ e ↦ hx e.2.1

namespace Gate

variable {P : CyclePacking Γ J Z M} (A : Gate G K X P)

def hits : Set V := Set.range A.hit

def bPoints : Set V := A.hits ∪ A.path.tips

def aPoints : Set V := P.covered \ A.bPoints

def unused : Set V := P.uncovered \ A.path.used

def aPairs : SimpleGraph V := within P.old A.aPoints

def bPairs : SimpleGraph V := within P.old A.bPoints

lemma hit_mem (i : X) : A.hit i ∈ (A.path.path i).vertices :=
  (A.path.path i).vertex_of_adj (A.crossed i)

lemma hit_injective : Function.Injective A.hit := by
  intro i j he
  apply A.path.unique (A.hit_mem i)
  rw [he]
  exact A.hit_mem j

lemma distinct : Disjoint A.hits A.path.tips := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i, rfl⟩ ⟨j, eq⟩
  have same : A.hit i ∈ (A.path.path j).vertices := eq ▸ A.path.finish j
  obtain rfl := A.path.unique (A.hit_mem i) same
  exact (A.pair i).ne eq.symm

lemma b_used : A.bPoints ⊆ A.path.used := by
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact ⟨i, A.hit_mem i⟩
  · exact ⟨i, A.path.finish i⟩

lemma exactly_one (i : X) : (A.path.path i).vertices ∩ P.covered ⊆
    {A.hit i, A.path.tip i} := by
  rintro v ⟨hv, h⟩
  rcases A.inside i hv with eq | away | hb
  · exact (Set.disjoint_left.mp A.outside (eq.symm ▸ i.property) (P.cover h)).elim
  · exact (away.2 h).elim
  · exact hb

lemma used_subset : A.path.used ⊆ X ∪ (P.uncovered ∪ A.bPoints) := by
  rintro v ⟨i, hi⟩
  rcases A.inside i hi with h | h | h | h
  · exact .inl (h.symm ▸ i.property)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨i, h.symm⟩))
  · exact .inr (.inr (.inr ⟨i, (show v = A.path.tip i from h).symm⟩))

lemma b_of_used (hv : x ∈ P.covered) (hx : x ∈ A.path.used) : x ∈ A.bPoints := by
  rcases A.used_subset hx with h | h | h
  · exact (Set.disjoint_left.mp A.outside h (P.cover hv)).elim
  · exact (h.2 hv).elim
  · exact h

lemma a_unused : Disjoint A.aPoints A.path.used :=
  Set.disjoint_left.mpr fun _ hx hu ↦ hx.2 (A.b_of_used hx.1 hu)

variable [Finite V]

lemma b_covered : A.bPoints ⊆ P.covered := by
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact P.default_match.inside (A.pair i)
  · exact P.default_match.inside (A.pair i).symm

lemma hits_interior : A.hits ⊆ A.path.interior := by
  intro v hv
  refine ⟨A.b_used (.inl hv), ?_⟩
  rintro (hx | ht)
  · exact Set.disjoint_left.mp A.outside hx (P.cover (A.b_covered (.inl hv)))
  · exact Set.disjoint_left.mp A.distinct hv ht

omit [Finite V] in
lemma interior : A.path.interior ⊆ P.uncovered ∪ A.hits := by
  intro x hx
  rcases A.used_subset hx.1 with h | h | h | h
  · exact (hx.2 (.inl h)).elim
  · exact .inl h
  · exact .inr h
  · exact (hx.2 (.inr h)).elim

lemma isolated (e : P.new.Adj x y) (hx : x ∈ A.path.used) : y ∉ A.path.used :=
  fun hy ↦ A.safe e (A.b_of_used (P.alternate_match.inside e) hx)
    (A.b_of_used (P.alternate_match.inside e.symm) hy)

lemma stable ⦃x y : V⦄ (e : P.old.Adj x y) (hx : x ∈ A.bPoints) : y ∈ A.bPoints := by
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact .inr ⟨i, P.default_match.once (A.pair i) e⟩
  · exact .inl ⟨i, P.default_match.once (A.pair i).symm e⟩

lemma b_matching : MatchingOn A.bPairs A.bPoints :=
  P.default_match.within _ A.b_covered A.stable

lemma a_matching : MatchingOn A.aPairs A.aPoints :=
  P.default_match.within _ (fun _ h ↦ h.1)
    (fun _ _ e h ↦ ⟨P.default_match.inside e.symm, fun hy ↦ h.2 (A.stable e.symm hy)⟩)

lemma division : A.aPairs ⊔ A.bPairs = P.old := by
  apply le_antisymm
  · exact sup_le (fun _ _ e ↦ e.1) (fun _ _ e ↦ e.1)
  · intro x y e
    by_cases h : x ∈ A.bPoints
    · exact .inr ⟨e, h, A.stable e h⟩
    · exact .inl ⟨e, ⟨P.default_match.inside e, h⟩,
        ⟨P.default_match.inside e.symm, fun k ↦ h (A.stable e.symm k)⟩⟩

omit [Finite V] in
lemma disjoint : Disjoint A.aPairs A.bPairs := by
  exact SimpleGraph.disjoint_left.mpr fun _ _ a b ↦ a.2.1.2 b.2.1

lemma traversed : A.bPairs.Adj x y ↔
    ∃ i, (x = A.hit i ∧ y = A.path.tip i) ∨ (x = A.path.tip i ∧ y = A.hit i) := by
  constructor
  · rintro ⟨e, hx, _⟩
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, .inl ⟨rfl, P.default_match.once e (A.pair i)⟩⟩
    · exact ⟨i, .inr ⟨rfl, P.default_match.once e (A.pair i).symm⟩⟩
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨A.pair i, .inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩⟩
    · exact ⟨(A.pair i).symm, .inr ⟨i, rfl⟩, .inl ⟨i, rfl⟩⟩

lemma b_in_path : A.bPairs ≤ A.path.graph := by
  intro u v e
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := A.traversed.mp e
  · exact Chvatal.SwitchPath.le_unionGraph A.path.path i (A.crossed i)
  · exact Chvatal.SwitchPath.le_unionGraph A.path.path i (A.crossed i).symm

end Gate
end VTHam.Exits
