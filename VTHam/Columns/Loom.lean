import VTHam.Columns.Complete
import VTHam.Columns.Link

/-!
The interface of the postponed matching step. The auxiliary graph J
may be chosen after the candidates, but before making the fixed
connections. Only the actual graph K is used for coverage.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Columns
open Widths Orbit

variable {V X P C : Type} {ℓ k a u : ℕ} {G K O : SimpleGraph V}
    {Y : Set V} {v : X → V} {F : Turns X C}

structure Weave (P : Type) (F : Turns X C) (v : X → V) (G K : SimpleGraph V)
    (Y : Set V) (cap k : ℕ) where
  port : Ports P X
  eq : port.cap = cap
  w : C → Bool
  H : SimpleGraph V
  sub : H ≤ G
  paths : Threads port v (H ⊔ K)
  support : (H ⊔ K).support = Y
  scale : ℕ
  positive : 1 ≤ k
  long : Long (F.system port) w scale (k^2)
  dense : F.Rising port

namespace Weave
variable {c : ℕ} (T : Weave P F v G K Y c k)

def circuit [Finite X] (mark : Marked F T.w v O) : Circuit V k where
  X := X
  P := P
  C := C
  finite := by exact inferInstance
  port := T.port
  choice := F
  w := T.w
  v := v
  J := T.H ⊔ K
  O := O
  paths := T.paths
  marks := mark
  a := T.scale
  pos := T.positive
  long := T.long
  dense := T.dense

lemma coverage [Finite X] [Finite V] (mark : Marked F T.w v O) :
    (T.circuit mark).graph.support = Y :=
  (T.circuit mark).support.trans T.support

lemma subgraph [Finite X] {R : SimpleGraph V} (mark : Marked F T.w v O)
    (hg : G ≤ R) (hk : K ≤ R) (ho : O ≤ R) :
    (T.circuit mark).graph ≤ R := sup_le (sup_le (T.sub.trans hg) hk) ho

lemma away [Finite V] {x : V} (hx : x ∉ Y) : x ∉ T.H.support :=
  fun h ↦ hx (T.support ▸ (show x ∈ (T.H ⊔ K).support from support_mono le_sup_left h))

end Weave

structure Loom (g : Placement ℓ V) (s : Bool) (G J : SimpleGraph V)
    (a k u D : ℕ) : Prop where
  weave : ∀ {X C P : Type} [Finite X] [Finite C] {F : Turns X C} {v : X → V}
    {r : P → V} {D₀ : OrderData P} {K L : SimpleGraph V} {B : Set V},
    Junction D₀ F v r K L B → Tracks.PortsOn D₀ r g s →
    Numbers D₀.cap (ℓ-1) a k u → F.Thin v J a → Function.Injective v →
    Tracks.area g s ∩ B = Set.range r → Disjoint (Set.range r) (Set.range v) →
    L ≤ J → (∀ x, (L.neighborSet x).ncard ≤ D) → (∀ w x, L.Adj (v x) (v (F.F w x))) →
    ∃ w : Weave P F v G K (Tracks.area g s ∪ B) D₀.cap k, w.H.support = Tracks.area g s

end VTHam.Columns
