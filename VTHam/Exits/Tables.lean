import VTHam.Exits.GateRows

/-!
Endpoints and turns for both tables. B is the movable turn family of
its ordinary rows. A consists of the movable ordinary rows of A and
the fixed pairs left by the extension rows of B.
-/

namespace VTHam.Exits
noncomputable section
open SimpleGraph Columns
open scoped Classical

variable {V I R : Type*} {M : ℕ} {G : SimpleGraph V}
  {P Q : PackRows V I M} {O : OrdinaryRows G P} [Finite V]

omit [Finite V] in
private lemma range_subtype (S : Set V) : Set.range (Subtype.val : S → V) = S := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact v.property
  · exact fun hx => ⟨⟨x,hx⟩,rfl⟩

namespace PackRows

variable (P : PackRows V I M)

omit [Finite V] in
lemma second_endpoints : Set.range (Subtype.val : P.movable.X → V) = P.covered :=
  (range_subtype _).trans P.endpoints

lemma ordinary_only (x : P.movable.X) : P.movable.turns.ordinary (P.movable.turns.label x) :=
  trivial

lemma second_fixed (w : P.Name → Bool) (x : P.movable.X)
    (h : ¬P.movable.turns.ordinary (P.movable.turns.label x)) :
    (⊥ : SimpleGraph V).Adj x.val (P.movable.turns.F w x).val :=
  (h (P.ordinary_only x)).elim

end PackRows

namespace GateRows

abbrev AName (A : PackRows V R M) (Q : PackRows V I M) := A.Name ⊕ Q.Name

variable (F : GateRows O Q) (A : PackRows V R M)

lemma separate (h : Disjoint A.area Q.area) : Disjoint A.movable.ends F.fixed.ends := by
  rw [A.endpoints, F.fixed_ends]
  exact h.mono A.included (F.a_sub.trans Q.included)

variable (h : Disjoint A.area Q.area)

def first : TurnFamily V (AName A Q) :=
  TurnFamily.combine (F.separate A h)

lemma first_endpoints :
    Set.range (Subtype.val : (F.first A h).X → V) = A.covered ∪ F.aPoints := by
  rw [range_subtype, first, TurnFamily.combination, A.endpoints, F.fixed_ends]

lemma graph_first (w : AName A Q → Bool) :
    (F.first A h).graph w = A.movable.graph (w ∘ Sum.inl) ⊔ F.aPairs := by
  rw [first, TurnFamily.graph_combine, F.fixed_graph]

lemma first_marked (w : AName A Q → Bool) :
    Marked (F.first A h).turns w Subtype.val (A.movable.graph (w ∘ Sum.inl) ⊔ F.aPairs) :=
  (F.graph_first A h w) ▸ (F.first A h).marked w

lemma first_thin {a : ℕ} {J : SimpleGraph V} (joint : ∀ i, Q.J i = J)
    (small : 2 * (Nat.log 2 M + 2) ≤ 2 ^ (2*a)) :
    (F.first A h).turns.Thin Subtype.val J a := by
  apply (F.first A h).thin
  · rintro (c|c)
    · exact (A.short c).trans small
    · exact (Set.ncard_le_ncard (show F.slice c ⊆ Q.points c from Set.inter_subset_left)).trans
        ((Q.short c).trans small)
  · rintro (c|c) hn
    · exact (hn trivial).elim
    rw [← joint c.1]
    exact ((Q.cycles c.1).sparse c.2).mono Set.inter_subset_left

lemma first_fixed (w : AName A Q → Bool) (x : (F.first A h).X)
    (hn : ¬(F.first A h).turns.ordinary ((F.first A h).turns.label x)) :
    F.aPairs.Adj x.val ((F.first A h).turns.F w x).val := by
  change ¬ ((F.first A h).item ((F.first A h).name x)).ordinary at hn
  cases he : (F.first A h).name x with
  | inl i =>
    rw [he] at hn
    exact (hn trivial).elim
  | inr i =>
    exact F.fixed_le i (TurnFamily.right_edge (F.separate A h) w x he)

lemma ordinary_edge (w : AName A Q → Bool) (x : (F.first A h).X)
    (ho : (F.first A h).turns.ordinary ((F.first A h).turns.label x)) :
    (A.movable.graph (w ∘ Sum.inl)).Adj x.val ((F.first A h).turns.F w x).val := by
  change ((F.first A h).item ((F.first A h).name x)).ordinary at ho
  cases he : (F.first A h).name x with
  | inl i =>
    exact iSup_adj.mpr ⟨i,TurnFamily.left_edge (F.separate A h) w x he⟩
  | inr i =>
    rw [he] at ho
    exact False.elim ho

lemma gate_of_endpoint (x : (F.first A h).X) {c : Q.Name} (hx : x.val ∈ Q.points c) :
    (F.first A h).turns.label x = Sum.inr c := by
  have hq : x.val ∈ Q.area := Q.included (Q.cover c hx)
  change (F.first A h).name x = _
  cases he : (F.first A h).name x with
  | inl i =>
    have hv := (F.first A h).at_name x he.symm
    exact (Set.disjoint_left.mp h (A.included (A.cover i hv)) hq).elim
  | inr i =>
    have hv : x.val ∈ F.slice i := (F.first A h).at_name x he.symm
    exact congrArg Sum.inr (Q.name_unique hv.1 hx)

lemma gate_edge_label (w : AName A Q → Bool) (x : (F.first A h).X) {c : Q.Name}
    (e : (Q.old c).Adj x.val ((F.first A h).turns.F w x).val) :
    (F.first A h).turns.label x = Sum.inr c :=
  F.gate_of_endpoint A h x ((Q.ringAt c).default_match.inside e)

end GateRows

end
end VTHam.Exits
