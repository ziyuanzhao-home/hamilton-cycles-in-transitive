import VTHam.Exits.PackRows
import VTHam.Exits.Combine

/-!
The second family uses one row of extensions per row of ordinary
cycles. Traversed pairs belong to B. All remaining default pairs are
turns of A. Restricting the old matching to the latter pairs preserves
the short-ball bound on every individual gate.
-/

namespace VTHam.Exits
noncomputable section

open SimpleGraph
open scoped Classical

variable {V I R : Type*} {M : ℕ} {G : SimpleGraph V} {P : PackRows V I M}

structure GateRows (O : OrdinaryRows G P) (Q : PackRows V I M) where
  K : I → SimpleGraph V
  row : ∀ i, Gate G (K i) (O.row i).free (Q.cycles i)

namespace GateRows

variable {Q : PackRows V I M} {O : OrdinaryRows G P} (F : GateRows O Q)

/-- The fixed gate edges for A, on all rows. -/
def aPairs := ⨆ i, (F.row i).aPairs

def bPairs := ⨆ i, (F.row i).bPairs

def extensions := ⨆ i, (F.row i).path.graph

def aPoints := ⋃ i, (F.row i).aPoints

def bPoints := ⋃ i, (F.row i).bPoints

def slice (c : Q.Name) := Q.points c ∩ (F.row c.1).aPoints

def fixedAt (c : Q.Name) := Exits.within (Q.old c) (F.slice c)

lemma a_sub : F.aPoints ⊆ Q.covered :=
  Set.iUnion_mono fun _ _ h => h.1

lemma no_overlap : Disjoint F.aPairs F.bPairs := by
  apply SimpleGraph.disjoint_left.mpr
  intro x y hx hy
  obtain ⟨i,hi⟩ := iSup_adj.mp hx
  obtain ⟨j,hj⟩ := iSup_adj.mp hy
  have ai : x ∈ (F.row i).aPoints := hi.2.1
  have bj : x ∈ (F.row j).bPoints := hj.2.1
  by_cases he : i = j
  · subst j
    exact ai.2 bj
  · have hab : x ∈ (Q.cycles j).covered := by
      obtain ⟨k,hk⟩ := iSup_adj.mp hj.1
      exact (Q.cycles j).point (((Q.cycles j).item k).edge_mem (.inl hk))
    exact Set.disjoint_left.mp (Q.disjoint he)
      ((Q.cycles i).cover ai.1) ((Q.cycles j).cover hab)

lemma fixedWithin (c : Q.Name) : F.fixedAt c ≤ (F.row c.1).aPairs :=
  fun _ _ e => ⟨Q.old_row c e.1,e.2.1.2,e.2.2.2⟩

lemma fixed_le (c : Q.Name) : F.fixedAt c ≤ F.aPairs :=
  (F.fixedWithin c).trans (le_iSup (fun i => (F.row i).aPairs) c.1)

variable [Finite V]

lemma defaults (c : Q.Name) : Q.old c ≤ F.aPairs ⊔ F.bPairs := by
  have h := Q.old_row c
  rw [← (F.row c.1).division] at h
  exact h.trans (sup_le_sup (le_iSup (fun i => (F.row i).aPairs) c.1)
    (le_iSup (fun i => (F.row i).bPairs) c.1))

lemma split_old : F.aPairs ⊔ F.bPairs = ⨆ c, Q.old c := by
  apply le_antisymm _ (iSup_le F.defaults)
  have row_le (i : I) : (Q.cycles i).old ≤ ⨆ c, Q.old c :=
    iSup_le fun j => le_iSup_of_le (Sigma.mk i j) le_rfl
  exact sup_le (iSup_le fun i => (show (F.row i).aPairs ≤ (Q.cycles i).old from
    fun _ _ e => e.1).trans (row_le i)) (iSup_le fun i =>
      (show (F.row i).bPairs ≤ (Q.cycles i).old from fun _ _ e => e.1).trans (row_le i))

lemma traversed : F.bPairs ≤ F.extensions :=
  iSup_mono fun i => (F.row i).b_in_path

lemma fixed_matching (c : Q.Name) : MatchingOn (F.fixedAt c) (F.slice c) := by
  apply MatchingOn.within (Q.ringAt c).default_match _ (fun _ h => h.1)
  intro x y e h
  have edge := Q.old_row c e
  exact ⟨(Q.ringAt c).default_match.inside e.symm, (Q.cycles _).default_match.inside edge.symm,
    fun hy => h.2.2 ((F.row _).stable edge.symm hy)⟩

lemma at_gate {x y : V} (c : Q.Name) (e : (Q.old c).Adj x y) (ea : F.aPairs.Adj x y) :
    (F.fixedAt c).Adj x y := by
  have s := Q.old_row c e
  have ha : (F.row c.1).aPairs.Adj x y := by
    rw [← (F.row c.1).division] at s
    exact s.resolve_right (fun hb => SimpleGraph.disjoint_left.mp F.no_overlap x y ea
      (iSup_adj.mpr ⟨_,hb⟩))
  exact ⟨e, ⟨(Q.ringAt c).default_match.inside e,ha.2.1⟩,
    (Q.ringAt c).default_match.inside e.symm, ha.2.2⟩

def fixed : TurnFamily V Q.Name where
  item c := TurnPiece.fixed (F.fixed_matching c)
  disjoint := fun _ _ hn => (Q.separate hn).mono Set.inter_subset_left Set.inter_subset_left

lemma fixed_graph (w : Q.Name → Bool) : F.fixed.graph w = F.aPairs := by
  refine le_antisymm (iSup_le F.fixed_le) ?_
  intro x y e
  have h : (⨆ c, Q.old c).Adj x y := by rw [← F.split_old]; exact .inl e
  obtain ⟨c,hc⟩ := iSup_adj.mp h
  exact iSup_adj.mpr ⟨c,F.at_gate c hc e⟩

lemma fixed_ends : F.fixed.ends = F.aPoints := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨c.1,hc.2⟩
  · intro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := (Q.cycles i).member hi.1
    exact Set.mem_iUnion.mpr ⟨⟨i,j⟩,hj,hi⟩

lemma a_matching : MatchingOn F.aPairs F.aPoints := by
  rw [← F.fixed_graph (fun _ => false), ← F.fixed_ends]
  exact F.fixed.graph_matching _

lemma b_matching : MatchingOn F.bPairs F.bPoints := by
  let T : TurnFamily V I := {
    item := fun i => TurnPiece.fixed (F.row i).b_matching
    disjoint := by
      intro i j h
      exact (Q.disjoint h).mono ((F.row i).b_covered.trans (Q.cycles i).cover)
        ((F.row j).b_covered.trans (Q.cycles j).cover)
  }
  exact T.graph_matching (fun _ => false)

end GateRows

end
end VTHam.Exits
