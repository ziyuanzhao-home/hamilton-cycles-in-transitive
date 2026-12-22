import VTHam.Columns.Junction
import VTHam.Columns.Physical
import VTHam.Columns.Rails

/-!
A straight run visits the columns in order. The fixed part of the
table may connect the ends of two runs, but it never enters a run.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Columns
open Records

variable {V X P C W : Type*} {D : OrderData P} {F : Turns X C}
  {v : X → V} {p : P → V} {N : Network V W} {live : W → Bool}
  {J K L : SimpleGraph V} {U B : Set V} {d : ℕ}

structure Straight (D : OrderData P) (p : P → V) (N : Network V W) (live : W → Bool)
    (d : ℕ) (J : SimpleGraph V) (U : Set V) where
  rail : P → P
  back : Function.Involutive rail
  free : ∀ i, rail i ≠ i
  balance : ∀ i, D.rank i + D.rank (rail i) + 1 = D.cap
  slot : W → Option P
  pieces : ∀ i, ∃ T, N.Trace (fun _ _ ↦ False) (p i) (p (rail i)) d 0 T ∧
    T.ncard = d ∧ ∀ j ∈ T, live j = true ∧ (slot j = some i ∨ slot j = some (rail i))
  segments : Segments J U (Set.range p)
  run : ∀ i, J.Reachable (p i) (p (rail i))
  independent : ∀ i j, ¬ J.Adj (p i) (p j)

lemma Hop.short {x y : V} (h : Hop L x y) (fixed : L ≤ N.fixed) : Short N x y := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q.length,hq,?_⟩
  clear hq
  induction q with
  | nil => exact .nil _
  | cons e _ ih => exact .free (fixed e) ih

namespace Straight
variable (S : Straight D p N live d J U) (H : Junction D F v p K L B)

def ports : Ports P X where
  rail := S.rail
  rail_back := S.back
  rail_free := S.free
  enter := H.enter
  turn := H.turn
  start := H.start
  terminal := H.terminal
  across := H.across
  different := H.different
  rank := D.rank
  cap := D.cap
  bound := D.bound
  rise {i j} e := by
    have h := H.rise e
    have r := S.balance i
    omega

lemma rising : F.Rising (S.ports H) := by
  intro w x hx
  have h := H.gate w x hx
  have r := S.balance (H.enter x)
  change D.rank (S.rail (H.enter x)) < D.rank (H.enter (F.F w x))
  omega

def rails (fixed : L ≤ N.fixed) : Rails (S.ports H) N v live d where
  port := p
  slot := S.slot
  pieces := S.pieces
  term x := (H.terminal_short x).short fixed
  gap i j h := (H.cross_short i j h).short fixed

theorem physical [Finite V] (inj : Function.Injective v)
    (meet : U ∩ B = Set.range p) (apart : Disjoint (Set.range p) (Set.range v)) :
    Physical (S.ports H) v p J K U B := by
  refine ⟨inj,S.segments,H.fixed,meet,apart,?_,S.run,H.to_port,H.continueAt⟩
  apply SimpleGraph.disjoint_left.mpr
  intro x y e f
  have atPort {x y} (e : J.Adj x y) (f : K.Adj x y) : x ∈ Set.range p :=
    meet ▸ (show x ∈ U ∩ B from ⟨S.segments.adj e,H.fixed.adj f⟩)
  obtain ⟨i,rfl⟩ := atPort e f
  obtain ⟨j,rfl⟩ := atPort e.symm f.symm
  exact S.independent i j e

end Straight
end VTHam.Columns
