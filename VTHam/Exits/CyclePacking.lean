import VTHam.Exits.Rings
import VTHam.Exits.Packing

/-!
Maximal disjoint packings of short cycles. The sparsity bound is
measured in J and every edge of both matchings belongs to Γ.
All selectable matching states use precisely the same vertex set.
-/

namespace VTHam.Exits

open SimpleGraph
open scoped Classical

variable {V : Type*} {Γ J : SimpleGraph V} {Z : Set V} {M D q : ℕ}

structure CyclePacking (Γ J : SimpleGraph V) (Z : Set V) (M : ℕ) where
  blocks : Set (Set V)
  disjoint : blocks.PairwiseDisjoint id
  inside : ∀ S ∈ blocks, S ⊆ Z
  item : blocks → Ring Γ
  used : ∀ i, (item i).points = i.val
  short : ∀ i, (item i).walk.length ≤ 2 * (Nat.log 2 M + 2)
  sparse : ∀ i, Short.Sparse J (item i).points

namespace CyclePacking

variable (P : CyclePacking Γ J Z M) {x y : V}

def covered : Set V := ⋃₀ P.blocks

def uncovered : Set V := Z \ P.covered

lemma point {i : P.blocks} : (P.item i).points ⊆ P.covered := by
  rw [P.used]
  exact fun _ h ↦ ⟨_, i.property, h⟩

lemma cover : P.covered ⊆ Z := by
  rintro _ ⟨S, hS, h⟩
  exact P.inside S hS h

lemma member (h : x ∈ P.covered) : ∃ i, x ∈ (P.item i).points := by
  obtain ⟨S, hS, hx⟩ := h
  exact ⟨⟨S, hS⟩, by rw [P.used]; exact hx⟩

lemma apart : Pairwise fun i j ↦ Disjoint (P.item i).points (P.item j).points := by
  intro i j ne
  rw [P.used, P.used]
  exact P.disjoint i.property j.property (fun eq ↦ ne (Subtype.ext eq))

lemma unique {i j} (hi : x ∈ (P.item i).points) (hj : x ∈ (P.item j).points) : i = j :=
  Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (P.apart ne) hi hj

def selected (s : P.blocks → Bool) : SimpleGraph V := ⨆ i, (P.item i).state (s i)

def old : SimpleGraph V := P.selected fun _ ↦ false

def new : SimpleGraph V := P.selected fun _ ↦ true

def graph : SimpleGraph V := P.old ⊔ P.new

lemma selected_le (s : P.blocks → Bool) : P.selected s ≤ Γ :=
  iSup_le fun i ↦ (P.item i).state_le (s i)

lemma graph_le : P.graph ≤ Γ := sup_le (P.selected_le _) (P.selected_le _)

lemma graph_iff : P.graph.Adj x y ↔ ∃ i, (P.item i).graph.Adj x y := by
  change ((⨆ i, (P.item i).old) ⊔ (⨆ i, (P.item i).new) : SimpleGraph V).Adj x y ↔ _
  simp only [sup_adj, iSup_adj, Ring.graph, exists_or]

def same (x y : V) : Prop := ∃ i, x ∈ (P.item i).points ∧ y ∈ (P.item i).points

lemma same_symm : P.same x y → P.same y x := by
  rintro ⟨i, h, k⟩
  exact ⟨i, k, h⟩

lemma neighbors (e : P.graph.Adj x y) : P.same x y := by
  obtain ⟨i, hi⟩ := P.graph_iff.mp e
  exact ⟨i, (P.item i).edge_mem hi, (P.item i).edge_mem hi.symm⟩

variable [Finite V]

lemma selected_match (s : P.blocks → Bool) : MatchingOn (P.selected s) P.covered := by
  intro v
  have at_point {w} (e : (P.selected s).Adj v w) :
      ∃ i, v ∈ (P.item i).points ∧ ((P.item i).state (s i)).Adj v w := by
    obtain ⟨i, hi⟩ := iSup_adj.mp e
    exact ⟨i, ((P.item i).state_match _).inside hi, hi⟩
  split
  next hv =>
    obtain ⟨i, hi⟩ := P.member hv
    have eq : (P.selected s).neighborSet v = ((P.item i).state (s i)).neighborSet v := by
      ext w
      constructor
      · intro e
        obtain ⟨j, hj, edge⟩ := at_point e
        obtain rfl := P.unique hi hj
        exact edge
      · exact fun e ↦ iSup_adj.mpr ⟨i, e⟩
    rw [eq, (P.item i).state_match, ite_eq_left hi]
  next hv =>
    rw [Set.ncard_eq_zero]
    apply Set.eq_empty_of_forall_notMem
    intro w e
    obtain ⟨i, hi, _⟩ := at_point e
    exact hv (P.point hi)

lemma default_match : MatchingOn P.old P.covered := P.selected_match _

lemma alternate_match : MatchingOn P.new P.covered := P.selected_match _

lemma state_disjoint : Disjoint P.old P.new := by
  apply SimpleGraph.disjoint_left.mpr
  intro x y h k
  obtain ⟨i, hi⟩ := iSup_adj.mp h
  obtain ⟨j, hj⟩ := iSup_adj.mp k
  have hx := (P.item i).default_match.inside hi
  have hy := (P.item j).alternate_match.inside hj
  obtain rfl := P.unique hx hy
  exact SimpleGraph.disjoint_left.mp (P.item i).disjoint x y hi hj

lemma degree (v : V) : (P.graph.neighborSet v).ncard ≤ 2 := by
  rw [graph, neighborSet_sup]
  refine (Set.ncard_union_le _ _).trans ?_
  rw [P.default_match, P.alternate_match]
  split <;> decide

lemma small_class (x : V) : {y | P.same x y}.ncard ≤ 2 * (Nat.log 2 M + 2) := by
  by_cases h : x ∈ P.covered
  · obtain ⟨i, hi⟩ := P.member h
    refine (Set.ncard_le_ncard (t := (P.item i).points) ?_).trans ?_
    · rintro y ⟨j, hj, hy⟩
      obtain rfl := P.unique hi hj
      exact hy
    · rw [Ring.size]
      exact P.short i
  · have e : {y | P.same x y} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨j, hj, _⟩
      exact h (P.point hj)
    rw [e, Set.ncard_empty]
    exact Nat.zero_le _

lemma near_class (x v : V) (s : ℕ) :
    ({y | P.same x y} ∩ ball J v s).ncard ≤ 500 * (1 + s) := by
  by_cases h : x ∈ P.covered
  · obtain ⟨i, hi⟩ := P.member h
    refine Short.Sparse.mono (P.sparse i) ?_ v s
    rintro y ⟨j, hj, hy⟩
    obtain rfl := P.unique hi hj
    exact hy
  · have e : {y | P.same x y} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨j, hj, _⟩
      exact h (P.point hj)
    simp [e]

end CyclePacking

theorem pack_cycles [Finite V] (Γ J : SimpleGraph V) (Z : Set V) (M : ℕ)
    (c : V → Bool) (opp : ∀ ⦃x y⦄, Γ.Adj x y → c x ≠ c y)
    (d : 8 ≤ D) (l : 2 * D ≤ q)
    (deg : ∀ x, (J.neighborSet x).ncard + 1 ≤ D ^ 10) :
    ∃ P : CyclePacking Γ J Z M, NoPatch Γ P.uncovered M q := by
  let ok (S : Set V) := S ⊆ Z ∧ ∃ C : Ring Γ, C.points = S ∧
      C.walk.length ≤ 2 * (Nat.log 2 M + 2) ∧ Short.Sparse J C.points
  let fam : Set (Set (Set V)) := {F | F.PairwiseDisjoint id ∧ ∀ S ∈ F, ok S}
  have hn : fam.Nonempty := ⟨∅, by simp [fam]⟩
  obtain ⟨F, ⟨dis, good⟩, maxF⟩ := fam.toFinite.exists_maximal hn
  choose C eq small sparse using fun i : F ↦ (good i.val i.property).2
  let P : CyclePacking Γ J Z M :=
    ⟨F, dis, fun _ h ↦ (good _ h).1, C, eq, small, sparse⟩
  refine ⟨P, ?_⟩
  intro S sub ne size lo
  obtain ⟨T, sub', short, sp⟩ := sparse_ring c opp d deg ne size
    (fun x hx ↦ l.trans (lo x hx))
  have unused : T.points ⊆ P.uncovered := sub'.trans sub
  have add : insert T.points F ∈ fam := by
    refine ⟨dis.insert ?_, ?_⟩
    · intro U hU _
      exact Set.disjoint_left.mpr fun x hx hy ↦ (unused hx).2 ⟨U, hU, hy⟩
    · rintro U (rfl | hU)
      · exact ⟨fun _ h ↦ (unused h).1, T, rfl, short, sp⟩
      · exact good U hU
  have mem : T.points ∈ F := maxF add (Set.subset_insert _ _) (Set.mem_insert _ _)
  obtain ⟨v, hv⟩ := T.nonempty
  exact (unused hv).2 ⟨T.points, mem, hv⟩

end VTHam.Exits
