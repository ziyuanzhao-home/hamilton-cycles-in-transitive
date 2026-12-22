import VTHam.Cuts.Track
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
Each link is regarded as one cell, including both of its ends. An edge
incident with the cell either stays inside or is one of the two marked
edges by which the cycle enters and leaves the cell.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical

namespace VTHam.Cuts
variable {X E V : Type*}

namespace Track
variable (T : Track X E)

def rev (x : X) : X := T.next (T.flip x)

@[simp] lemma rev_rev (x) : T.rev (T.rev x) = x := by
  unfold rev
  rw [T.back, T.undo]

@[simp] lemma rev_next (x) : T.rev (T.next x) = T.flip x := T.back x

@[simp] lemma inverse (x) : T.next (T.rev (T.next x)) = T.rev x := by rw [T.rev_next]; rfl

lemma backwards (x) (i) : T.go (T.rev (T.go x i)) i = T.rev x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [T.from_next (T.rev _), T.succ x, T.inverse, ih]

lemma prev (x) (i) : T.next (T.rev (T.go x (i+1))) = T.rev (T.go x i) := by
  rw [T.succ, T.inverse]

lemma previous_edge (x) (i) : T.edge (T.rev (T.go x (i+1))) = T.edge (T.go x i) := by
  rw [T.succ, T.rev_next, T.mirror]

end Track

/-- J is the union of the links. The marked matching edges form the
transitions between cells. The two directions through a cell have
the same vertex set. -/
structure Cells (T : Track X (Sym2 V)) (G J : SimpleGraph V) where
  cell : X → Set V
  entry : X → V
  enter : ∀ x, entry x ∈ cell x
  same : ∀ x, cell (T.rev x) = cell x
  inside : ∀ x v, v ∈ cell x → G.Reachable v (entry x)
  cover : ∀ v ∈ G.support, ∃ x, v ∈ cell x
  edge : ∀ x, T.edge x = s(entry (T.rev x),entry (T.next x))
  adj : ∀ x, G.Adj (entry (T.rev x)) (entry (T.next x))
  move : ∀ x v, v ∈ cell x → ∀ w, G.Adj v w →
    (J.Adj v w ∧ w ∈ cell x) ∨
    (s(v,w) = T.edge x ∧ w ∈ cell (T.next x)) ∨
    (s(v,w) = T.edge (T.rev x) ∧ w ∈ cell (T.next (T.rev x)))

namespace Cells
variable {T : Track X (Sym2 V)} {G J : SimpleGraph V} (A : Cells T G J)

lemma exit_mem (x) : A.entry (T.rev x) ∈ A.cell x := A.same x ▸ A.enter (T.rev x)

lemma reach_next (x) : G.Reachable (A.entry x) (A.entry (T.next x)) :=
  (A.inside x _ (A.exit_mem x)).symm.trans (A.adj x).reachable

lemma travel (x : X) {v : V} (hv : v ∈ A.cell x) (i) :
    G.Reachable v (A.entry (T.go x i)) := by
  induction i with
  | zero => exact A.inside x _ hv
  | succ i ih =>
    rw [T.succ]
    exact ih.trans (A.reach_next _)

lemma reach_exit (x : X) {v : V} (hv : v ∈ A.cell x) (i) :
    G.Reachable v (A.entry (T.rev (T.go x i))) :=
  (A.travel _ hv i).trans (A.inside _ _ (A.exit_mem _)).symm

end Cells
end VTHam.Cuts
