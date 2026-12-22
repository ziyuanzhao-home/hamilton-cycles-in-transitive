import VTHam.Columns.Near
import VTHam.Columns.Threads
import VTHam.Exits.Classification

/-!
From actual disjoint matching graphs to the involutions used by
the orientation argument. A name can refer to the movable matching
on an ordinary cycle or to a fixed subset of the pairs of a gate.
Empty fixed subsets are permitted.
-/

namespace VTHam.Exits

open SimpleGraph Columns
open scoped Classical

noncomputable section

structure TurnPiece (V : Type*) where
  points : Set V
  ordinary : Prop
  state : Bool → SimpleGraph V
  matching : ∀ b, MatchingOn (state b) points
  alternate : ordinary → Disjoint (state false) (state true)
  constant : ¬ordinary → state false = state true

namespace TurnPiece

variable {V : Type*} {Γ J : SimpleGraph V} {Z : Set V} {M : ℕ}

def ofRing (R : Ring Γ) : TurnPiece V where
  points := R.points
  ordinary := True
  state := R.state
  matching := R.state_match
  alternate _ := R.disjoint
  constant h := (h trivial).elim

def fixed {H : SimpleGraph V} {S : Set V} (h : MatchingOn H S) : TurnPiece V where
  points := S
  ordinary := False
  state _ := H
  matching _ := h
  alternate h := h.elim
  constant _ := rfl

lemma bit (T : TurnPiece V) (b b' : Bool) {x y : V} (e : (T.state b).Adj x y)
    (e' : (T.state b').Adj x y) (ord : T.ordinary) : b = b' := by
  have h := SimpleGraph.disjoint_left.mp (T.alternate ord) x y
  cases b <;> cases b' <;> first | rfl | exact (h e e').elim | exact (h e' e).elim

lemma fixed_bit (T : TurnPiece V) (b b' : Bool) (no : ¬ T.ordinary) :
    T.state b = T.state b' := by
  cases b <;> cases b' <;> first | rfl | exact T.constant no | exact (T.constant no).symm

end TurnPiece

structure TurnFamily (V C : Type*) where
  item : C → TurnPiece V
  disjoint : Pairwise fun i j => Disjoint (item i).points (item j).points

namespace TurnFamily

variable {V C : Type*} (P : TurnFamily V C)

def ends := ⋃ i, (P.item i).points
abbrev X := ↥P.ends

def graph (w : C → Bool) := ⨆ i, (P.item i).state (w i)

lemma member (x : P.X) : ∃ i, x.val ∈ (P.item i).points := Set.mem_iUnion.mp x.property

def name (x : P.X) : C := (P.member x).choose

lemma belongs (x : P.X) : x.val ∈ (P.item (P.name x)).points := (P.member x).choose_spec

lemma unique {i j : C} {v : V} (hi : v ∈ (P.item i).points) (hj : v ∈ (P.item j).points) :
    i = j := Classical.byContradiction fun hne => Set.disjoint_left.mp (P.disjoint hne) hi hj

lemma name_eq {i : C} (x : P.X) (hx : x.val ∈ (P.item i).points) : P.name x = i :=
  P.unique (P.belongs x) hx

lemma at_name (x : P.X) {i : C} (he : i = P.name x) : x.val ∈ (P.item i).points :=
  he.symm ▸ P.belongs x

variable [Finite V]

lemma graph_matching (w : C → Bool) : MatchingOn (P.graph w) P.ends := by
  intro v
  split
  next hv =>
    let i := P.name ⟨v,hv⟩
    have hi : v ∈ (P.item i).points := P.belongs _
    have h : (P.graph w).neighborSet v = ((P.item i).state (w i)).neighborSet v := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,e⟩ := iSup_adj.mp hx
        have eq := P.unique hi ((P.item j).matching (w j) |>.inside e)
        exact eq.symm ▸ e
      · exact fun e => iSup_adj.mpr ⟨_,e⟩
    rw [h, (P.item i).matching, ite_eq_left hi]
  next hv =>
    rw [Set.ncard_eq_zero]
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨i,e⟩ := iSup_adj.mp hx
    exact hv (Set.mem_iUnion.mpr ⟨i, ((P.item i).matching _).inside e⟩)

lemma crosses (w : C → Bool) (x : P.X) :
    ∃ y : P.X, ((P.item (P.name x)).state (w (P.name x))).Adj x.val y.val := by
  have h := (P.item (P.name x)).matching (w (P.name x))
  obtain ⟨y,e,-⟩ := h.unique (P.belongs x)
  exact ⟨⟨y, Set.mem_iUnion.mpr ⟨_,h.inside e.symm⟩⟩, e⟩

def turn (w : C → Bool) (x : P.X) : P.X := (P.crosses w x).choose

lemma edge_at (w : C → Bool) (x : P.X) :
    ((P.item (P.name x)).state (w (P.name x))).Adj x.val (P.turn w x).val :=
  (P.crosses w x).choose_spec

lemma edge (w : C → Bool) (x : P.X) : (P.graph w).Adj x.val (P.turn w x).val :=
  iSup_adj.mpr ⟨_,P.edge_at w x⟩

lemma same (w : C → Bool) (x : P.X) : P.name (P.turn w x) = P.name x :=
  P.name_eq _ (((P.item (P.name x)).matching _).inside (P.edge_at w x).symm)

lemma back (w : C → Bool) : Function.Involutive (P.turn w) :=
  fun x => Subtype.ext ((P.graph_matching w).once (P.edge w _) (P.edge w x).symm)

lemma bit (w w' : C → Bool) (x : P.X) :
    P.turn w x = P.turn w' x ↔ ((P.item (P.name x)).ordinary → w (P.name x) = w' (P.name x)) := by
  let i := P.name x
  constructor
  · intro eq
    have h := P.edge_at w x
    rw [eq] at h
    exact (P.item i).bit _ _ h (P.edge_at w' x)
  · intro he
    have eq : (P.item i).state (w i) = (P.item i).state (w' i) := by
      by_cases h : (P.item i).ordinary
      · exact congrArg (P.item i).state (he h)
      · exact (P.item i).fixed_bit _ _ h
    have e : ((P.item i).state (w i)).Adj x.val (P.turn w' x).val := by
      rw [eq]
      exact P.edge_at _ _
    exact Subtype.ext (((P.item i).matching _).once (P.edge_at w x) e)

def turns : Turns P.X C where
  label := P.name
  ordinary := fun i => (P.item i).ordinary
  F := P.turn
  back := P.back
  free := fun w x he => (P.edge w x).ne (congrArg Subtype.val he.symm)
  same := P.same
  bit := P.bit

lemma marked (w : C → Bool) : Marked P.turns w Subtype.val (P.graph w) where
  edge := P.edge w
  only := by
    intro x y e
    let i : P.X := ⟨x, (P.graph_matching w).inside e⟩
    exact ⟨i, rfl, (P.graph_matching w).once e (P.edge w i)⟩

lemma sites (x : P.X) : P.turns.sites Subtype.val x = (P.item (P.name x)).points := by
  ext v
  constructor
  · rintro ⟨y,he,rfl⟩
    exact P.at_name y he
  · intro h
    let y : P.X := ⟨v, Set.mem_iUnion.mpr ⟨_,h⟩⟩
    exact ⟨y, (P.name_eq y h).symm, rfl⟩

lemma thin {a : ℕ} (J : SimpleGraph V) (h : ∀ i, (P.item i).points.ncard ≤ 2^(2*a))
    (sparse : ∀ i, ¬ (P.item i).ordinary → Short.Sparse J (P.item i).points) :
    P.turns.Thin Subtype.val J a where
  all x := by rw [P.sites]; exact h _
  gate x hn s := by rw [P.sites]; exact sparse _ hn _ _

end TurnFamily

end

end VTHam.Exits
