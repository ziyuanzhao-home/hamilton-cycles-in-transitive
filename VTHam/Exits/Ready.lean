import VTHam.Exits.GateData
import VTHam.Exits.Tables
import VTHam.Columns.Cycles

/-!
The table hypotheses for opening gates follow from the two long
orientations. For the first table only ordinary edges may be cut.
For the second, the extensions are part of the physical link graph.
-/

namespace VTHam.Exits.GateRows
noncomputable section
open SimpleGraph Columns
open scoped Classical

variable {V I R U W : Type*} {M a k m q : ℕ} {G D E C B : SimpleGraph V}
  {P Q : PackRows V I M} {O : OrdinaryRows G P}
  (F : GateRows O Q) (A : PackRows V R M) (h : Disjoint A.area Q.area)

section Early

variable [Finite V] {u : Ports U (F.first A h).X} {w : AName A Q → Bool}

lemma edge_read (inj : Function.Injective (Subtype.val : (F.first A h).X → V))
    (c : Q.Name) (x : (F.first A h).X)
    (e : ((F.first A h).turns.realize u w inj).track.edge x ∈ (Q.old c).edgeSet) :
    ((F.first A h).turns.system u).name x = .inr c := by
  rw [Cuts.Realization.edge] at e
  exact F.gate_edge_label A h w (u.mate x) ((Q.old c).mem_edgeSet.mp e)

lemma cut_retains (w : AName A Q → Bool) (D : SimpleGraph V)
    (cut : C ≤ A.movable.graph (w ∘ Sum.inl)) :
    F.aPairs ≤ (D ⊔ (F.first A h).graph w) \ C := by
  rw [F.graph_first]
  intro x y e
  refine ⟨.inr (.inr e), fun hc => ?_⟩
  have hp : x ∈ A.movable.ends := (A.movable.graph_matching _).inside (cut hc)
  have hq : x ∈ F.fixed.ends := by rw [F.fixed_ends]; exact F.a_matching.inside e
  exact Set.disjoint_left.mp (F.separate A h) hp hq

lemma off_links (p : Threads u Subtype.val D)
    (long : Orbit.Long ((F.first A h).turns.system u) w a k) (hk : 1 ≤ k)
    (apart : Disjoint D.support B.support) (ext : F.extensions ≤ B)
    (c : Q.Name) ⦃x y⦄ (e : (Q.old c).Adj x y) : ¬ D.Adj x y := by
  rcases F.defaults c e with e | e
  · exact p.apart (F.first_marked A h w) long hk (.inr e)
  · intro d
    exact Set.disjoint_left.mp apart d.left_mem_support
      (ext (F.traversed e)).left_mem_support

end Early

variable [Fintype V]

theorem first_data {u : Ports U (F.first A h).X} {w : AName A Q → Bool}
    (p : Threads u Subtype.val D) (long : Orbit.Long ((F.first A h).turns.system u) w a k)
    (hk : 1 ≤ k) (cut : C ≤ A.movable.graph (w ∘ Sum.inl))
    (cov : ((F.first A h).turns.realize u w p.one).track.Covered C.edgeSet m)
    (sm : 2*m ≤ k) (apart : Disjoint D.support B.support) (ext : F.extensions ≤ B) :
    Join.GateFamily ((D ⊔ (F.first A h).graph w) \ C) B Q.old Q.new ∧
    (∀ t, {c | Join.visits ((D ⊔ (F.first A h).graph w) \ C) Q.old c t}.ncard ≤ k) ∧
    Join.Hit (D ⊔ (F.first A h).graph w) C := by
  let T := F.first A h
  have marked := T.marked w
  let cells := p.cells marked
  have dis : Disjoint ((D ⊔ T.graph w) \ C).support B.support := by
    apply apart.mono_left
    rw [← p.covered marked]
    exact support_mono (fun _ _ e => e.1)
  have off := F.off_links A h p long hk apart ext
  have once (c : Q.Name) : Join.SparseCuts ((D ⊔ T.graph w) \ C) (Q.old c) := by
    refine cells.once cov sm (off c) ?_
    exact (T.turns.realize u w p.one).once (c := Sum.inr c) long
      (fun he => he) (F.edge_read A h p.one c)
  exact ⟨F.gateFamily dis (F.cut_retains A h w D cut) (F.traversed.trans ext) once,
    cells.visits_le cov separated off sm,cells.hit cov⟩

theorem second_data {u : Ports W P.movable.X} {w : P.Name → Bool}
    (p : Threads u Subtype.val E)
    (long : Orbit.Long (P.movable.turns.system u) w a k)
    (ext : F.extensions ≤ E) :
    ∃ o : Join.Options (E ⊔ P.movable.graph w) Q.old (Join.Active (E ⊔ P.movable.graph w))
        (P.movable.graph w).edgeSet, ∀ i, k ≤ {e | o.owner e = i}.ncard := by
  have marked := P.movable.marked w
  refine Join.ordinary_options (F.routes (ext.trans le_sup_left)) le_sup_right
    (marked.degree p.one) (O.free_end w) ?_
  apply (p.cells marked).many_ordinary ((P.movable.turns.realize u w p.one).long long)
  intro x
  rw [Cuts.Realization.edge]
  exact marked.edge (u.mate x)

omit [Fintype V] in
/-- The bound used for both the gate conflict graph and the short
relation, on the actual unordered edge support of a gate. -/
lemma gate_size [Finite V] (small : 2 * (Nat.log 2 M + 2) ≤ q) (c : Q.Name) :
    (Q.old c).support.ncard ≤ q := by
  rw [Q.old_support]
  exact (Q.short c).trans small

end
end VTHam.Exits.GateRows
