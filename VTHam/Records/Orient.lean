import VTHam.Records.Trace
import VTHam.Routing.Hall

/-!
A bounded outdegree orientation on a small set. Assign its internal
labelled inputs to slots at their ends by Hall. This works for parallel
labels coming from different layers as well.
-/
noncomputable section
open Set
open scoped Classical

namespace VTHam.Records.Network
open Routing
variable {V W : Type*} {N : Network V W} {Z : Set V} {d : ℕ}

structure Direction (N : Network V W) where
  tail : W → V
  choice : ∀ i, tail i = N.src i ∨ tail i = N.dst i

namespace Direction
variable (D : N.Direction)

def out (Z : Set V) (x : V) := {i ∈ N.internal Z | D.tail i = x}

def small (Z : Set V) (d : ℕ) : Prop := ∀ x, (D.out Z x).ncard ≤ d

theorem tail_or {x y i} (h : N.Uses i x y) :
    D.tail i = x ∨ D.tail i = y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact D.choice i
  · exact Or.symm (D.choice i)

theorem trivial (N : Network V W) [Finite W] (hi : ∀ x, (N.inc x).ncard ≤ d) :
    ∃ D : N.Direction, D.small univ d := by
  let D : N.Direction := ⟨N.src, fun _ ↦ .inl rfl⟩
  refine ⟨D,fun x ↦ le_trans (Set.ncard_le_ncard ?_) (hi x)⟩
  exact fun _ h ↦ .inl h.2.symm

end Direction

theorem orient [Finite W] [Finite V]
    (sparse : ∀ T ⊆ Z, (N.internal T).ncard ≤ d * T.ncard) :
    ∃ D : N.Direction, D.small Z d := by
  let B := N.internal Z
  let L (i : B) : Set (V × Fin d) := {p | i.val ∈ N.inc p.1}
  have h (S : Set B) : S.ncard ≤ (collect L S).ncard := by
    let T := {x | ∃ i ∈ S, i.val ∈ N.inc x}
    have sub : T ⊆ Z := by
      rintro x ⟨i,_,(rfl|rfl)⟩
      · exact i.property.1
      · exact i.property.2
    have inner : Subtype.val '' S ⊆ N.internal T := by
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi,.inl rfl⟩,⟨i,hi,.inr rfl⟩⟩
    have hall : T ×ˢ (Set.univ : Set (Fin d)) ⊆ collect L S := by
      rintro ⟨x,k⟩ ⟨⟨i,hi,e⟩,_⟩
      exact ⟨i,hi,e⟩
    have bound := (Set.ncard_le_ncard inner).trans (sparse _ sub)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at bound
    refine (le_trans bound (le_trans (le_of_eq ?_) (Set.ncard_le_ncard hall)))
    rw [Set.ncard_prod,Set.ncard_univ,Nat.card_fin, Nat.mul_comm]
  obtain ⟨f,one,mem⟩ := hall L h
  let a (i : W) := if hi : i ∈ B then (f ⟨i,hi⟩).1 else N.src i
  have sel (i) : a i = N.src i ∨ a i = N.dst i := by
    dsimp only [a]
    split
    next h => exact mem ⟨i,h⟩
    next => exact .inl rfl
  let D : N.Direction := ⟨a,sel⟩
  refine ⟨D,?_⟩
  intro x
  let emb (i : D.out Z x) : B := ⟨i.val,i.property.1⟩
  have eq (i : D.out Z x) : (f (emb i)).1 = x := by
    have h : a i.val = x := i.property.2
    simpa only [a, dite_eq_left (show i.val ∈ B from i.property.1)] using h
  have inj : Function.Injective (fun i : D.out Z x ↦ (f (emb i)).2) := by
    intro i j e
    have same := one (Prod.ext ((eq i).trans (eq j).symm) e)
    exact Subtype.ext (congrArg (fun z : B ↦ z.val) same)
  simpa only [Nat.card_coe_set_eq,Nat.card_fin] using Nat.card_le_card_of_injective _ inj

end VTHam.Records.Network
