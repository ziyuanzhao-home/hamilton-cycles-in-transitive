import VTHam.Cuts.Edges
import VTHam.Cuts.Count
import VTHam.Routing.Wire

/-!
Simultaneous cuts with two prescribed starts. The interval argument
works with the same fixed edge set as the doubled Hall argument.
-/
noncomputable section
open SimpleGraph Chvatal Chvatal.Access
open scoped Classical
namespace VTHam.Cuts
open Exits Routing

variable {X V E : Type*} {G O H R : SimpleGraph V} {T : Track X (Sym2 V)}
  {Z₁ Z₂ U : Set V} {b L k t : ℕ} {o : Orient O E}

/-- The two reference matchings specify in advance the first vertex
in each of the switch layers for every prospective cut. -/
structure Starts (o : Orient O E) (R : SimpleGraph V) (Z₁ Z₂ : Set V) where
  left : E → V
  right : E → V
  inj₁ : Function.Injective left
  inj₂ : Function.Injective right
  in₁ : ∀ e, left e ∈ Z₁
  in₂ : ∀ e, right e ∈ Z₂
  out₁ : ∀ e, o.x e ∉ Z₁ ∪ Z₂
  out₂ : ∀ e, o.y e ∉ Z₁ ∪ Z₂
  edge₁ : ∀ e, R.Adj (o.x e) (left e)
  edge₂ : ∀ e, R.Adj (o.y e) (right e)

structure Banks (G H : SimpleGraph V) (Z₁ Z₂ : Set V) (b : ℕ) where
  left : PacketPacking H Z₁ b
  right : PacketPacking H Z₂ b
  pos : 1 ≤ b
  sub : H ≤ G
  exp₁ : Expands H Z₁ left.uncovered
  exp₂ : Expands H Z₂ right.uncovered
  dis : Disjoint Z₁ Z₂

def Starts.destination {I : Type*} (s : Starts o R Z₁ Z₂) (f : I → E) : I ⊕ I → V :=
  Sum.elim (s.left ∘ f) (s.right ∘ f)

variable (s : Starts o R Z₁ Z₂)

structure Selection (G H : SimpleGraph V) (T : Track X (Sym2 V))
    (s : Starts o R Z₁ Z₂) (k : ℕ) where
  centers : Set X
  inhabited : Nonempty ↥centers
  cut : centers → E
  distinct : Function.Injective cut
  m : ℕ
  small : 2*m ≤ k
  cover : T.Covered (o.cut cut).edgeSet m
  routes : Approaches G H R (Z₁ ∪ Z₂) (o.root cut) (s.destination cut)

theorem select [Finite X] [Nonempty X] [Finite V] [Finite E]
    (B : Banks G H Z₁ Z₂ b) (rs : R ≤ G)
    (freq : T.Frequent o.key L) (long : T.Long (k^2)) (hk : 1 ≤ k)
    (scale : 6 * (9 * b^2 * L) ≤ k) :
    Nonempty (Selection G H T s k) := by
  have pos := B.pos
  have pn : 0 < 9 * b ^ 2 := by positivity
  have gap : 9 * b^2 * L ≤ k^2 := by
    have : k ≤ k^2 := Nat.le_self_pow (by decide) _
    omega
  obtain ⟨q⟩ := T.maximal_lists o.key freq long gap pn
  let l (i : q.centers) := T.window o.key (9*b^2*L) i
  obtain ⟨f,one,hf,⟨paths⟩⟩ := choose_accesses B.left B.right B.pos B.sub rs
    le_rfl le_rfl B.exp₁ B.exp₂ B.dis o.x o.y s.left s.right o.left o.right
    s.inj₁ s.inj₂ o.cross s.out₁ s.out₂ s.in₁ s.in₂ s.edge₁ s.edge₂ l q.disjoint q.size
  refine ⟨⟨q.centers,q.inhabited,f,one,3*(9*b^2*L),by omega,?_,paths⟩⟩
  rw [o.edgeSet]
  exact q.cover hf

namespace Selection
variable {s} (p : Selection G H T s k)

theorem even [Finite X] : Even (Nat.card (↥p.centers ⊕ ↥p.centers)) := by
  rw [Nat.card_sum]
  exact ⟨_,rfl⟩

theorem connect [Finite X] [Finite V] (P : Fifteen G (Z₁ ∪ Z₂) U t)
    (ht : 0 < t) (sub : H ≤ G)
    (off : Disjoint (Z₁ ∪ Z₂) U) (out : Disjoint O.support U) :
    ∃ M : Prepared G (o.root p.cut) U, Wired p.routes.e P M := by
  let _ := p.inhabited
  refine p.routes.wire P ht sub off ?_ p.even
  intro i hi
  have h : o.root p.cut i ∈ (o.cut p.cut).support := by
    rw [o.support]
    exact ⟨i,rfl⟩
  exact Set.disjoint_left.mp out (support_mono (o.sub p.cut) h) hi

end Selection
end VTHam.Cuts
