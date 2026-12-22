import VTHam.Columns.Leaves
import VTHam.Columns.Turns
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
A certificate for the actual union of the links. Its connected
components serve as the cells of the cut argument.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
namespace VTHam.Columns
open Cuts

variable {V X P C : Type*} {A : Ports P X} {v : X → V}
  {J O : SimpleGraph V} {F : Turns X C} {w : C → Bool}

/-- Properties visible on the original, unsuppressed paths. -/
structure Threads (A : Ports P X) (v : X → V) (J : SimpleGraph V) : Prop where
  one : Function.Injective v
  ends : ∀ x, (J.neighborSet (v x)).ncard = 1
  internal : ∀ y ∈ J.support, y ∉ Set.range v → (J.neighborSet y).ncard = 2
  paired : ∀ x, J.Reachable (v x) (v (A.mate x))
  exposed : ∀ y ∈ J.support, ∃ x, J.Reachable y (v x)

/-- The full matching (ordinary edges and any default A-pairs). -/
structure Marked (F : Turns X C) (w : C → Bool) (v : X → V) (O : SimpleGraph V) : Prop where
  edge : ∀ x, O.Adj (v x) (v (F.F w x))
  only : ∀ {x y}, O.Adj x y → ∃ i, x = v i ∧ y = v (F.F w i)

namespace Threads

variable (p : Threads A v J)

include p in
theorem bound (x : V) : (J.neighborSet x).ncard ≤ 2 := by
  by_cases h : x ∈ J.support
  · by_cases he : x ∈ Set.range v
    · obtain ⟨i,rfl⟩ := he
      rw [p.ends]
      decide
    · exact (p.internal _ h he).le
  · have e : J.neighborSet x = ∅ := Set.eq_empty_of_forall_notMem fun y e ↦ h ⟨y,e⟩
    simp [e]

include p in
theorem in_support (x : X) : v x ∈ J.support := by
  have h := Set.nonempty_of_ncard_ne_zero (show (J.neighborSet (v x)).ncard ≠ 0 by
    rw [p.ends]; decide)
  exact h

include p in
theorem covered (M : Marked F w v O) : (J ⊔ O).support = J.support := by
  refine Set.Subset.antisymm ?_ (support_mono le_sup_left)
  rintro x ⟨y,e|e⟩
  · exact ⟨y,e⟩
  · obtain ⟨i,rfl,_⟩ := M.only e
    exact p.in_support _

variable [Finite V]

include p in
theorem ends_connected {x y : X} (h : J.Reachable (v x) (v y)) : y = x ∨ y = A.mate x := by
  have ne := p.one.ne (A.mate_free x).symm
  exact (two_leaves p.bound (p.ends x).le (p.ends _).le (p.ends y).le ne
    (p.paired x) h).imp (fun e ↦ p.one e) (fun e ↦ p.one e)

def cells (M : Marked F w v O) :
    Cells (F.realize A w p.one).track (J ⊔ O) J where
  cell x := {y | J.Reachable y (v x)}
  entry := v
  enter _ := .rfl
  same x := by
    ext y
    change J.Reachable y (v ((F.realize A w p.one).track.rev x)) ↔ J.Reachable y (v x)
    rw [Realization.rev]
    exact ⟨fun h ↦ h.trans (p.paired _).symm,fun h ↦ h.trans (p.paired _)⟩
  inside _ _ h := Reachable.mono le_sup_left h
  cover y hy := by
    rw [p.covered M] at hy
    exact p.exposed _ hy
  edge x := by rw [Realization.edge, Realization.rev]; rfl
  adj x := by
    rw [Realization.rev]
    exact .inr (M.edge (A.mate x))
  move x a ha b adj := by
    change J.Reachable a (v x) at ha
    rcases adj with e|e
    · exact .inl ⟨e,e.symm.reachable.trans ha⟩
    obtain ⟨i,rfl,rfl⟩ := M.only e
    rcases p.ends_connected ha.symm with h|h
    · subst x
      right; right
      rw [Realization.rev, Realization.edge]
      change s(v i,v (F.F w i)) = s(v (A.mate (A.mate i)),v (F.F w (A.mate (A.mate i)))) ∧
        J.Reachable (v (F.F w i)) (v (F.F w (A.mate (A.mate i))))
      rw [A.mate_back]
      exact ⟨rfl,.rfl⟩
    · subst i
      exact .inr (.inl ⟨rfl,.rfl⟩)

end Threads
end VTHam.Columns
