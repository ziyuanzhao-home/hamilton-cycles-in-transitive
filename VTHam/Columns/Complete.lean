import VTHam.Columns.Straight
import VTHam.Columns.Circuit

/-!
From a simultaneous choice of straight matchings to a spanning collection
of cycles on the vertices assigned to one table.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Columns
open Records Orbit

variable {V X P C W : Type} {D : OrderData P} {F : Turns X C}
  {v : X → V} {p : P → V} {N : Network V W} {live : W → Bool}
  {J K L G : SimpleGraph V} {U B : Set V} {d a k m : ℕ}

structure Numbers (cap d a k m : ℕ) : Prop where
  width : 321 ≤ d
  scale : 161 ≤ a
  enough : cap ≤ a
  low : a ≤ k
  high : k ≤ 2^(11*a)
  limit : 4*a^3*(cap*d) ≤ m

namespace Straight
variable [Fintype V] [Finite X] [Finite C] [Finite W]
    (S : Straight D p N live d J U) (H : Junction D F v p K L B)

theorem choose (ns : Numbers D.cap d a k m) (inj : Function.Injective v)
    (short : L ≤ N.fixed) (edges : ∀ w x, N.fixed.Adj (v x) (v (F.F w x)))
    (thin : F.Thin v G a) (inside : N.Inside G)
    (avoid : N.Avoid live (F.Near v G a d) d m) :
    ∃ w, Long (F.system (S.ports H)) w a (k^2) :=
  select_long (S.rails H short) ((show 6 ≤ 321 by decide).trans ns.width)
    inj edges inside avoid ns.limit thin (S.rising H) ns.scale ns.enough ns.low ns.high

def circuit (inj : Function.Injective v)
    (meet : U ∩ B = Set.range p) (apart : Disjoint (Set.range p) (Set.range v))
    {w : C → Bool} {O : SimpleGraph V} (marks : Marked F w v O)
    (pos : 1 ≤ k) (long : Long (F.system (S.ports H)) w a (k^2)) :
    Circuit V k where
  X := X
  P := P
  C := C
  finite := inferInstance
  port := S.ports H
  choice := F
  w := w
  v := v
  J := J ⊔ K
  O := O
  paths := (S.physical H inj meet apart).threads
  marks := marks
  a := a
  pos := pos
  long := long
  dense := S.rising H

include S H in
theorem support (inj : Function.Injective v)
    (meet : U ∩ B = Set.range p) (apart : Disjoint (Set.range p) (Set.range v)) :
    (J ⊔ K).support = U ∪ B :=
  (S.physical H inj meet apart).degrees.support

end Straight
end VTHam.Columns
