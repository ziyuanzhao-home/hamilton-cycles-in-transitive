import VTHam.Exits.Turns

/-!
A row family of disjoint cycle packings. A global name is a dependent
pair (row, component of that packing). Ordinary matchings use one bit
per name, gate matchings later retain only the A-pairs.
-/

namespace VTHam.Exits

noncomputable section
open SimpleGraph
open scoped Classical

structure PackRows (V I : Type*) (M : ℕ) where
  layer : I → Set V
  Γ : I → SimpleGraph V
  J : I → SimpleGraph V
  cycles : ∀ i, CyclePacking (Γ i) (J i) (layer i) M
  disjoint : Pairwise fun i j => Disjoint (layer i) (layer j)

variable {V I K : Type*} {M : ℕ}

namespace PackRows

variable (P : PackRows V I M)

abbrev Name := (i : I) × ↥(P.cycles i).blocks

def ringAt (c : P.Name) := (P.cycles c.1).item c.2

def points (c : P.Name) := (P.ringAt c).points

def covered := ⋃ i, (P.cycles i).covered

def area := ⋃ i, P.layer i

def old (c : P.Name) := (P.ringAt c).old
def new (c : P.Name) := (P.ringAt c).new

lemma inside (c : P.Name) : P.points c ⊆ P.layer c.1 :=
  (P.cycles c.1).point.trans (P.cycles c.1).cover

lemma cover (c : P.Name) : P.points c ⊆ P.covered :=
  (P.cycles c.1).point.trans (Set.subset_iUnion (fun i => (P.cycles i).covered) c.1)

lemma included : P.covered ⊆ P.area :=
  Set.iUnion_mono fun i => (P.cycles i).cover

lemma short (c : P.Name) : (P.points c).ncard ≤ 2 * (Nat.log 2 M + 2) := by
  rw [points, Ring.size]
  exact (P.cycles _).short _

lemma separate : Pairwise fun c d => Disjoint (P.points c) (P.points d) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  by_cases e : i = j
  · subst j
    exact (P.cycles i).apart (i := c) (j := d) (fun e => h (by rw [e]))
  · exact (P.disjoint e).mono (P.inside _) (P.inside _)

lemma name_unique {x : V} {c d : P.Name} (hc : x ∈ P.points c) (hd : x ∈ P.points d) :
    c = d := Classical.byContradiction fun h => Set.disjoint_left.mp (P.separate h) hc hd

lemma union_points : (⋃ c, P.points c) = P.covered := by
  refine Set.Subset.antisymm (Set.iUnion_subset P.cover) ?_
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := (P.cycles i).member hi
  exact Set.mem_iUnion.mpr ⟨⟨i,j⟩,hj⟩

def movable : TurnFamily V P.Name where
  item c := TurnPiece.ofRing (P.ringAt c)
  disjoint := P.separate

lemma endpoints : P.movable.ends = P.covered := P.union_points

lemma assignment (w : P.Name → Bool) : P.movable.graph w =
    ⨆ i : I, (P.cycles i).selected (fun j => w ⟨i,j⟩) := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨i,j⟩
    exact le_iSup_of_le i (le_iSup_of_le j le_rfl)
  · exact iSup_le fun i => iSup_le fun j => le_iSup_of_le (Sigma.mk i j) le_rfl

lemma edges (w : P.Name → Bool) : P.movable.graph w ≤ ⨆ i, P.Γ i := by
  rw [P.assignment]
  exact iSup_mono (fun i => (P.cycles i).selected_le _)

lemma movable_edges (w : P.Name → Bool) {x y : V} (e : (P.movable.graph w).Adj x y) :
    ∃ i, (P.cycles i).graph.Adj x y := by
  obtain ⟨⟨i,j⟩,e⟩ := iSup_adj.mp e
  refine ⟨i, (P.cycles i).graph_iff.mpr ⟨j,?_⟩⟩
  change (((P.cycles i).item j).state (w ⟨i,j⟩)).Adj x y at e
  cases h : w ⟨i,j⟩
  · exact .inl (by rw [h] at e; exact e)
  · exact .inr (by rw [h] at e; exact e)

variable [Finite V]

lemma thin (J : SimpleGraph V) {a : ℕ} (bound : 2 * (Nat.log 2 M + 2) ≤ 2 ^ (2*a)) :
    P.movable.turns.Thin Subtype.val J a :=
  P.movable.thin J (fun c => (P.short c).trans bound) (fun _ h => (h trivial).elim)

lemma old_support (c : P.Name) : (P.old c).support = P.points c := (P.ringAt c).old_support

lemma new_support (c : P.Name) : (P.new c).support = P.points c := (P.ringAt c).new_support

omit [Finite V] in
lemma old_row (c : P.Name) : P.old c ≤ (P.cycles c.1).old :=
  le_iSup_of_le c.2 le_rfl

omit [Finite V] in
lemma new_row (c : P.Name) : P.new c ≤ (P.cycles c.1).new :=
  le_iSup_of_le c.2 le_rfl

lemma thin_name {x y : V} (w : P.Name → Bool) (c : P.Name)
    (e : (P.movable.graph w).Adj x y) (hx : x ∈ P.points c) :
    ((P.ringAt c).state (w c)).Adj x y := by
  obtain ⟨j,ej⟩ := iSup_adj.mp e
  have he := P.name_unique hx (((P.ringAt j).state_match _).inside ej)
  subst j
  exact ej

end PackRows

structure OrdinaryRows (G : SimpleGraph V) (P : PackRows V I M) where
  last : I → Set V
  K : I → SimpleGraph V
  row : ∀ i, Ordinary G (K i) (last i) (P.cycles i)

namespace OrdinaryRows

variable {G : SimpleGraph V} {P : PackRows V I M} (O : OrdinaryRows G P)

def free := ⋃ i, (O.row i).free

lemma free_subset : O.free ⊆ P.covered :=
  Set.iUnion_mono fun _ _ h => h.1

lemma free_end (w : P.Name → Bool) ⦃x y : V⦄ (e : (P.movable.graph w).Adj x y) :
    x ∈ O.free ∨ y ∈ O.free := by
  obtain ⟨i,hi⟩ := P.movable_edges w e
  exact ((O.row i).free_end hi).imp (fun h => Set.mem_iUnion.mpr ⟨i,h⟩)
    (fun h => Set.mem_iUnion.mpr ⟨i,h⟩)

lemma row_unique {i j : I} {x : V} (hi : x ∈ (O.row i).free) (hj : x ∈ (O.row j).free) :
    i = j := Classical.byContradiction fun h => Set.disjoint_left.mp (P.disjoint h)
      ((O.row i).free_subset hi) ((O.row j).free_subset hj)

end OrdinaryRows

end
end VTHam.Exits
