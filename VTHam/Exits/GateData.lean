import VTHam.Exits.GateRows
import VTHam.Join.Alternating
import VTHam.Join.Options

/-!
The global gate hypotheses in the form consumed by Join. The
destinations are the tips, so the final edge of each extension
supplies a default gate contact without any new selection.
-/

namespace VTHam.Exits

noncomputable section
open SimpleGraph
open scoped Classical

variable {V I : Type*} {M : ℕ} {G A B : SimpleGraph V}
  {P Q : PackRows V I M} {O : OrdinaryRows G P}

namespace GateRows

variable (F : GateRows O Q)

def port (v : O.free) : (i : I) × ↥(O.row i).free :=
  let z := Set.mem_iUnion.mp v.property
  ⟨z.choose, v.val, z.choose_spec⟩

def dest (v : O.free) : V := (F.row (port v).1).path.tip (port v).2

lemma start_port (v : O.free) : (port v).2.val = v.val := rfl

lemma follows (v : O.free) : F.extensions.Reachable v.val (F.dest v) :=
  ((F.row (port v).1).path.reaches (port v).2).mono
    (le_iSup (fun i => (F.row i).path.graph) _)

lemma dest_gate (v : O.free) :
    ∃ c : Q.Name, c.1 = (port v).1 ∧
      (Q.old c).Adj (F.dest v) ((F.row (port v).1).hit (port v).2) := by
  obtain ⟨j,hj⟩ := iSup_adj.mp ((F.row (port v).1).pair (port v).2).symm
  exact ⟨⟨_,j⟩,rfl,hj⟩

lemma dest_edge (v : O.free) :
    F.extensions.Adj (F.dest v) ((F.row (port v).1).hit (port v).2) := by
  refine iSup_adj.mpr ⟨(port v).1,?_⟩
  exact Chvatal.SwitchPath.le_unionGraph (F.row (port v).1).path.path (port v).2
    ((F.row _).crossed (port v).2).symm

variable [Finite V]

lemma tips_disjoint {i j : I} (x : (O.row i).free) (y : (O.row j).free)
    (he : (F.row i).path.tip x = (F.row j).path.tip y) : x.val = y.val := by
  have hi : (F.row i).path.tip x ∈ Q.layer i :=
    (Q.cycles i).cover ((F.row i).b_covered (.inr ⟨x,rfl⟩))
  have hj : (F.row j).path.tip y ∈ Q.layer j :=
    (Q.cycles j).cover ((F.row j).b_covered (.inr ⟨y,rfl⟩))
  have eq : i = j := Classical.byContradiction fun hn =>
    Set.disjoint_left.mp (Q.disjoint hn) (he ▸ hi) hj
  subst j
  exact congrArg Subtype.val ((F.row i).path.tips_injective he)

lemma dest_injective : Function.Injective F.dest := by
  intro x y he
  exact Subtype.ext (F.tips_disjoint (port x).2 (port y).2 he)

def routes (sub : F.extensions ≤ B) : Join.FreeRoutes B Q.old O.free where
  dest := F.dest
  gate v := (F.dest_gate v).choose
  disjoint := F.dest_injective
  along v := (F.follows v).mono sub
  contact v := ⟨_, sub (F.dest_edge v), (F.dest_gate v).choose_spec.2⟩

lemma separated : Join.Separated Q.old := by
  intro c d hcd
  rw [Q.old_support,Q.old_support]
  exact Q.separate hcd

lemma used (inA : F.aPairs ≤ A) (inB : F.bPairs ≤ B) (c : Q.Name) :
    Q.old c ≤ A ⊔ B := (F.defaults c).trans (sup_le_sup inA inB)

lemma belongs (apart : Disjoint A.support B.support) (inA : F.aPairs ≤ A)
    {c : Q.Name} {x : V} (hx : x ∈ Q.points c) (hb : x ∈ B.support) :
    x ∈ (F.row c.1).bPoints := by
  have hc := (Q.cycles c.1).point (i := c.2) hx
  by_contra no
  have ha : x ∈ F.aPoints := Set.mem_iUnion.mpr ⟨c.1,hc,no⟩
  have ha' : x ∈ F.aPairs.support := F.a_matching.support.symm ▸ ha
  exact Set.disjoint_left.mp apart (support_mono inA ha') hb

lemma isolated (apart : Disjoint A.support B.support) (inA : F.aPairs ≤ A)
    (c : Q.Name) ⦃x y : V⦄ (e : (Q.new c).Adj x y) (hb : x ∈ B.support) :
    y ∉ B.support := by
  intro hy
  have hx' := F.belongs apart inA (c := c) ((Q.ringAt c).alternate_match.inside e) hb
  have hy' := F.belongs apart inA (c := c) ((Q.ringAt c).alternate_match.inside e.symm) hy
  exact (F.row c.1).safe (Q.new_row c e) hx' hy'

omit [Finite V] in
lemma gateFamily [Fintype V] (apart : Disjoint A.support B.support)
    (inA : F.aPairs ≤ A) (inB : F.bPairs ≤ B)
    (once : ∀ c, Join.SparseCuts A (Q.old c)) :
    Join.GateFamily A B Q.old Q.new := by
  have same (c : Q.Name) : (Q.old c).support = (Q.new c).support :=
    (Q.old_support c).trans (Q.new_support c).symm
  refine ⟨separated, F.used inA inB, ?_, same, ?_, ?_, F.isolated apart inA, once⟩
  · intro c
    exact Join.fresh_of_sparse apart (F.used inA inB c) (same c).symm.le (once c)
      (F.isolated apart inA c)
  · intro c v
    rw [PackRows.old, Ring.old_degree]
    split <;> decide
  · intro c v
    rw [PackRows.new, Ring.new_degree]
    split <;> decide

end GateRows
end
end VTHam.Exits
