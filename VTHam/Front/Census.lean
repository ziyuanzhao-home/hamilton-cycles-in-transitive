import VTHam.Front.Opened

/-!
Account for all vertices after the switches have been connected.
Only the roots and the interior of the reserve are allowed to drop
out of the remaining set.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Front
open Columns Exits Join

variable {V K : Type} {k t q : ℕ} {A B : Circuit V k}
    {E Z Y F : Set V} {G H R M₀ : SimpleGraph V}
    {P : Fifteen G Z E t} {X S : Finset V}

structure Census (A : Circuit V k) (Y F : Set V) (X S : Finset V) : Prop where
  disjoint : Disjoint A.graph.support (Y ∪ F)
  free : Disjoint Y F
  full : A.graph.support ∪ Y ∪ F = {v | v ∉ X}
  frozen : (↑S : Set V) ⊆ Y

namespace Opened
variable (d : Opened A H R P) (c : Census A Y (Z ∪ E) X S)

def rest (d : Opened A H R P) := (Z ∪ E) ∩ d.M.remaining

include c in
lemma deleted [Fintype V] [DecidableEq V] : (↑X : Set V) ⊆ d.M.remaining := by
  intro x hx
  by_contra bad
  have he : x ∈ A.graph.support ∪ Y ∪ (Z ∪ E) :=
    (d.used bad).elim (fun e ↦ .inl (.inl (d.subset e))) Or.inr
  rw [c.full] at he
  exact he hx

variable [Fintype V] [DecidableEq V]

include c in
lemma coverage (eq : B.graph.support = Y ∪ d.rest) :
    A.graph.support ∪ B.graph.support =
      Set.range d.r ∪ (d.M.remaining ∩ {x | x ∉ X}) := by
  rw [eq,← c.full]
  ext x
  constructor
  · intro hx
    have forward : x ∈ A.graph.support ∪ Y ∪ (Z ∪ E) :=
      hx.elim (fun h ↦ .inl (.inl h)) (fun h ↦ h.elim (fun e ↦ .inl (.inr e))
        (fun e ↦ .inr e.1))
    by_cases rem : x ∈ d.M.remaining
    · exact .inr ⟨rem,forward⟩
    rcases d.used rem with h|h
    · exact .inl h
    rcases hx with ha|hy|he
    · exact (Set.disjoint_left.mp c.disjoint ha (.inr h)).elim
    · exact (Set.disjoint_left.mp c.free hy h).elim
    · exact (rem he.2).elim
  · rintro (h|⟨rem,(ha|hy)|he⟩)
    · exact .inl (d.subset h)
    · exact .inl ha
    · exact .inr (.inl hy)
    · exact .inr (.inr ⟨he,rem⟩)

include c in
theorem tables (eq : B.graph.support = Y ∪ d.rest)
    (ha : A.graph ≤ G) (hb : B.graph ≤ G ⊔ M₀)
    (exactB : ∀ x ∈ S, ∀ y ∈ S, B.graph.Adj x y ↔ M₀.Adj x y) :
    Tables d.M X S M₀ A.graph B.graph d.C where
  first := A.cycles
  second := B.cycles
  apart := by
    rw [eq]
    exact c.disjoint.mono_right (Set.union_subset_union (Set.Subset.refl _) Set.inter_subset_left)
  cuts := d.cuts
  roots := d.roots
  matching x := by rw [← ncard_neighborSet]; exact d.matching x
  hit := A.cells.hit d.cover
  deleted := d.deleted c
  cover := d.coverage c eq
  frozen := by rw [eq]; exact c.frozen.trans Set.subset_union_left
  trueA := ha
  trueB := hb
  exactB := exactB

def witness [Finite K] {gates pairs : K → SimpleGraph V} {free : Set V}
    (c : Census A Y (Z ∪ E) X S) (eq : B.graph.support = Y ∪ d.rest)
    (ha : A.graph ≤ G) (hb : B.graph ≤ G ⊔ M₀)
    (exactB : ∀ x ∈ S, ∀ y ∈ S, B.graph.Adj x y ↔ M₀.Adj x y)
    (doors : Doors G S A B gates pairs free q) (space : 2*q^2 + 2 < k) :
    Witness G X S M₀ :=
  doors.witness (d.tables c eq ha hb exactB) d.ordinary d.cover d.short space

end Opened
end VTHam.Front
