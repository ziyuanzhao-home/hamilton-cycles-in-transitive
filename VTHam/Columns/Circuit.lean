import VTHam.Columns.Cycles
import VTHam.Columns.Safe

/-!
The same certificate describes either family, before cutting the first
family and before opening gates in the second. Its graph lives on the
original vertex type, including isolated vertices outside its support.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Columns
open Cuts Orbit

variable {V : Type} {k : ℕ}

structure Circuit (V : Type) (k : ℕ) where
  X : Type
  P : Type
  C : Type
  finite : Finite X
  port : Ports P X
  choice : Turns X C
  w : C → Bool
  v : X → V
  J : SimpleGraph V
  O : SimpleGraph V
  paths : Threads port v J
  marks : Marked choice w v O
  a : ℕ
  pos : 1 ≤ k
  long : Long (choice.system port) w a (k^2)
  dense : choice.Rising port

namespace Circuit
variable (B : Circuit V k)

def graph := B.J ⊔ B.O

def track := (B.choice.realize B.port B.w B.paths.one).track

def cells [Finite V] : Cells B.track B.graph B.J := B.paths.cells B.marks

lemma step (x) : B.track.edge x = s(B.v (B.port.mate x), B.v (B.choice.F B.w (B.port.mate x))) :=
  rfl

lemma track_long : B.track.Long (k^2) :=
  (B.choice.realize B.port B.w B.paths.one).long B.long

lemma freq {E : Type} (f : E → Sym2 V)
    (h : ∀ x, B.choice.ordinary (B.choice.label x) →
      ∃ e, s(B.v x,B.v (B.choice.F B.w x)) = f e) :
    B.track.Frequent f B.port.cap :=
  (B.choice.realize B.port B.w B.paths.one).frequent f
    (B.choice.dense B.port B.dense) (fun x hx ↦ h _ hx)

lemma marked_le : B.O ≤ B.graph := le_sup_right

lemma real_le : B.J ≤ B.graph := le_sup_left

lemma support [Finite V] : B.graph.support = B.J.support := B.paths.covered B.marks

lemma positive (B : Circuit V k) : 1 ≤ k^2 := by
  have : 0 < k := B.pos
  exact Nat.succ_le_of_lt (by positivity)

lemma cycles [Finite V] : B.graph.IsCycles := B.paths.cycles B.marks B.long B.positive

lemma count_ordinary [Finite V] :
    ∀ v ∈ B.graph.support, k^2 ≤ (Join.onCycle B.graph B.O v).ncard :=
  B.paths.count_ordinary B.marks B.long

lemma matching [Finite V] (v) : (B.O.neighborSet v).ncard ≤ 1 := B.marks.degree B.paths.one v

lemma disjoint [Finite V] : Disjoint B.J B.O :=
  SimpleGraph.disjoint_left.mpr fun _ _ e f ↦ B.paths.apart B.marks B.long B.positive f e

lemma opposite [Finite V] {D H : SimpleGraph V} {m : ℕ}
    (cov : B.track.Covered D.edgeSet m) (sm : 2*m ≤ k)
    (off : ∀ ⦃x y⦄, H.Adj x y → ¬B.J.Adj x y)
    {c : B.C} (gate : ¬B.choice.ordinary c)
    (tag : ∀ x, H.Adj (B.v x) (B.v (B.choice.F B.w x)) → B.choice.label x = c) :
    Join.SparseCuts (B.graph \ D) H := by
  exact B.paths.sparse B.marks B.long cov
    (sm.trans (Nat.le_self_pow (by decide) _)) off gate tag

end Circuit
end VTHam.Columns
