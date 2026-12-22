import VTHam.Exits.Ready
import VTHam.Join.Tables

/-!
End-to-end gate selection and completion. All counting, sparse cuts
and opening conditions are proved from the two long walks on the
actual turn system. The remaining assumptions concern the physical
links, prescribed vertices and selected accesses.
-/

namespace VTHam.Exits
noncomputable section
open SimpleGraph Columns Chvatal.Access
open scoped Classical

variable {V I R U W : Type*} [Fintype V]
  {M a a' k m q : ℕ} {G D E C H : SimpleGraph V}
  {P Q : PackRows V I M} {O : OrdinaryRows G P}

namespace PackRows

omit [Fintype V] in
lemma selected_sub (P : PackRows V I M) (inc : ∀ i, P.Γ i ≤ G) (z : P.Name → Bool) :
    P.movable.graph z ≤ G :=
  (P.edges z).trans (iSup_le inc)

omit [Fintype V] in
lemma old_sub (P : PackRows V I M) (inc : ∀ i, P.Γ i ≤ G) (c : P.Name) :
    P.old c ≤ G := (P.ringAt c).old_le.trans (inc c.1)

omit [Fintype V] in
lemma new_sub (P : PackRows V I M) (inc : ∀ i, P.Γ i ≤ G) (c : P.Name) :
    P.new c ≤ G := (P.ringAt c).new_le.trans (inc c.1)

end PackRows

namespace GateRows

variable (F : GateRows O Q) (A : PackRows V R M) (h : Disjoint A.area Q.area)

lemma first_sub (incA : ∀ i, A.Γ i ≤ G) (incQ : ∀ i, Q.Γ i ≤ G)
    (w : AName A Q → Bool) : (F.first A h).graph w ≤ G := by
  rw [F.graph_first]
  refine sup_le (A.selected_sub incA _) ?_
  have hb : F.aPairs ⊔ F.bPairs ≤ G := F.split_old.le.trans (iSup_le (Q.old_sub incQ))
  exact le_sup_left.trans hb

/-- Here D and E contain the links before the turn matchings are
adjoined. Hence the support partition, disjointness and prescribed
matching conditions can all be checked before the orientations. -/
theorem complete_tables [Finite I] [DecidableEq V]
    {u : Ports U (F.first A h).X} {w : AName A Q → Bool}
    {v : Ports W P.movable.X} {z : P.Name → Bool}
    (p : Threads u Subtype.val D) (r : Threads v Subtype.val E)
    (longA : Orbit.Long ((F.first A h).turns.system u) w a k)
    (longB : Orbit.Long (P.movable.turns.system v) z a' (k^2))
    (cut : C ≤ A.movable.graph (w ∘ Sum.inl))
    (cov : ((F.first A h).turns.realize u w p.one).track.Covered C.edgeSet m)
    (sm : 2*m ≤ k) (apart : Disjoint D.support E.support) (ext : F.extensions ≤ E)
    (hk : 2*q^2 + 2 < k) (sq : 2 * (Nat.log 2 M + 2) ≤ q)
    (incA : ∀ i, A.Γ i ≤ G) (incP : ∀ i, P.Γ i ≤ G) (incQ : ∀ i, Q.Γ i ≤ G)
    {Y : Type*} {root : Y → V} {Z : Set V} (prep : Prepared G root Z)
    {X S : Finset V} (pres : Target.Supports S H)
    (roots : C.support = Set.range root)
    (deleted : (↑X : Set V) ⊆ prep.remaining)
    (cover : D.support ∪ E.support = Set.range root ∪ (prep.remaining ∩ {v | v ∉ X}))
    (frozen : (↑S : Set V) ⊆ E.support)
    (trueA : D ≤ G) (trueB : E ≤ G ⊔ H)
    (induced : ∀ x ∈ S, ∀ y ∈ S, E.Adj x y ↔ H.Adj x y)
    (clearP : Disjoint P.area (↑S : Set V)) (clearQ : Disjoint Q.area (↑S : Set V)) :
    ∃ J, Target.Completion G X S H J := by
  have h1 : 1 ≤ k := by omega
  have h2 : 1 ≤ k^2 := by nlinarith
  have ma := (F.first A h).marked w
  have mb := P.movable.marked z
  have dis : Disjoint D.support (E ⊔ P.movable.graph z).support := by
    rw [r.covered mb]
    exact apart
  obtain ⟨hf,hvis,hits⟩ := F.first_data A h p longA h1 cut cov sm dis (ext.trans le_sup_left)
  obtain ⟨o,large⟩ := F.second_data r longB ext
  have tables : Join.Tables prep X S H (D ⊔ (F.first A h).graph w)
      (E ⊔ P.movable.graph z) C := by
    refine ⟨p.cycles ma longA h1, r.cycles mb longB h2, ?_, ?_, roots, ?_, hits,
      deleted, ?_, ?_, sup_le trueA (F.first_sub A h incA incQ w),
      sup_le trueB ((P.selected_sub incP z).trans le_sup_left), ?_⟩
    · rw [p.covered ma]
      exact dis
    · rw [F.graph_first]
      exact cut.trans (le_sup_left.trans le_sup_right)
    · intro x
      rw [← ncard_neighborSet]
      refine (Set.ncard_le_ncard (show C.neighborSet x ⊆ (A.movable.graph (w ∘ Sum.inl)).neighborSet x from fun _ e => cut e)).trans ?_
      exact (A.movable.marked _).degree Subtype.val_injective x
    · rw [p.covered ma, r.covered mb]
      exact cover
    · exact frozen.trans (support_mono le_sup_left)
    · intro x hx y hy
      constructor
      · rintro (e|e)
        · exact (induced x hx y hy).mp e
        have hX := (P.movable.graph_matching z).inside e
        rw [P.endpoints] at hX
        exact (Set.disjoint_left.mp clearP (P.included hX) hx).elim
      · exact fun e => .inl ((induced x hx y hy).mpr e)
  have off (c : Q.Name) : Disjoint (Q.old c).support (↑S : Set V) := by
    rw [Q.old_support]
    exact clearQ.mono_left ((Q.cover c).trans Q.included)
  exact tables.complete pres hf (Q.new_sub incQ) off o hk large (gate_size sq) hvis

end GateRows
end
end VTHam.Exits
