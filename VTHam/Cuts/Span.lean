import VTHam.Cuts.Cells
import VTHam.Cuts.Windows

/-!
Two cuts enclosing a given state. They need not be consecutive.
The component after deletion of all the cuts cannot escape the
enclosed cells.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical

namespace VTHam.Cuts
variable {X V : Type*} {T : Track X (Sym2 V)} {G J C : SimpleGraph V} {m : ℕ}

structure Span (T : Track X (Sym2 V)) (C : SimpleGraph V) (m : ℕ) where
  start : X
  len : ℕ
  short : len < 2*m
  left : T.edge (T.rev start) ∈ C.edgeSet
  right : T.edge (T.go start len) ∈ C.edgeSet

namespace Span

lemma around (cov : T.Covered C.edgeSet m) (x) :
    ∃ q : Span T C m, ∃ i ≤ q.len, T.go q.start i = x := by
  obtain ⟨i,hi,hleft⟩ := cov (T.rev x)
  obtain ⟨t,ht,hright⟩ := cov x
  let z := T.rev (T.go (T.rev x) i)
  have hx : T.go z i = x := by unfold z; rw [T.backwards, T.rev_rev]
  have l : T.edge (T.rev z) ∈ C.edgeSet := by simpa only [z,T.rev_rev] using hleft
  have r : T.edge (T.go z (i+t)) ∈ C.edgeSet := by rw [T.plus,hx]; exact hright
  exact ⟨⟨z,i+t,by omega,l,r⟩, i, Nat.le_add_right _ _, hx⟩

variable (q : Span T C m) (A : Cells T G J)

def region : Set V := {v | ∃ i ≤ q.len, v ∈ A.cell (T.go q.start i)}

lemma stays {v w : V} (hv : v ∈ q.region A) (adj : (G \ C).Adj v w) :
    w ∈ q.region A := by
  obtain ⟨i,hi,hv⟩ := hv
  have notcut : s(v,w) ∉ C.edgeSet := adj.2
  rcases A.move _ _ hv w adj.1 with h | ⟨e,h⟩ | ⟨e,h⟩
  · exact ⟨i,hi,h.2⟩
  · by_cases he : i = q.len
    · rw [e,he] at notcut
      exact (notcut q.right).elim
    · exact ⟨i+1,by omega,by rw [T.succ]; exact h⟩
  · cases i with
    | zero =>
      rw [e,T.zero] at notcut
      exact (notcut q.left).elim
    | succ i =>
      rw [T.prev,A.same] at h
      exact ⟨i,by omega,h⟩

lemma close {v w : V} (hv : v ∈ q.region A) (h : (G \ C).Reachable v w) :
    w ∈ q.region A := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hv
  | cons e _ ih => exact ih (q.stays A hv e)

/-- Every surviving matching edge in the component occurs at an
interior position of the span. -/
lemma locate {v w : V} (hv : v ∈ q.region A) (adj : (G \ C).Adj v w)
    (outside : ¬ J.Adj v w) :
    ∃ i < q.len, T.edge (T.go q.start i) = s(v,w) := by
  obtain ⟨i,hi,hv⟩ := hv
  have notcut : s(v,w) ∉ C.edgeSet := adj.2
  rcases A.move _ _ hv w adj.1 with h | ⟨e,_⟩ | ⟨e,_⟩
  · exact (outside h.1).elim
  · by_cases he : i = q.len
    · rw [e,he] at notcut
      exact (notcut q.right).elim
    · exact ⟨i,by omega,e.symm⟩
  · cases i with
    | zero =>
      rw [e,T.zero] at notcut
      exact (notcut q.left).elim
    | succ i =>
      rw [T.previous_edge] at e
      exact ⟨i,by omega,e.symm⟩

end Span

theorem enclose (A : Cells T G J) (cov : T.Covered C.edgeSet m)
    {v} (hv : v ∈ G.support) : ∃ q : Span T C m, v ∈ q.region A := by
  obtain ⟨x,h⟩ := A.cover v hv
  obtain ⟨q,i,hi,e⟩ := Span.around cov x
  exact ⟨q,i,hi,by rwa [e]⟩

end VTHam.Cuts
