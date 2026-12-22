import VTHam.Widths.Placement
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
Pair the two unions of opposite half-columns. Their disjointness
allows one to read the two matchings together as a bijection.
-/
noncomputable section
open Set SimpleGraph
open scoped Classical
namespace VTHam.Columns
open Widths

variable {V : Type*} {U : Set V} {E : V → V → Prop} {side : V → Bool} {ℓ : ℕ}

structure Pairing (U : Set V) (side : V → Bool) (E : V → V → Prop) where
  f : V → V
  closed : ∀ x ∈ U, f x ∈ U
  back : ∀ x ∈ U, f (f x) = x
  cross : ∀ x ∈ U, side x ≠ side (f x)
  edge : ∀ x ∈ U, E x (f x)

lemma paired {H : SimpleGraph U}
    (ok : ∃ M : H.Subgraph, M.IsPerfectMatching)
    (legit : ∀ ⦃x y⦄, H.Adj x y → side x.val ≠ side y.val ∧ E x.val y.val) :
    Nonempty (Pairing U side E) := by
  obtain ⟨M,hm⟩ := ok
  have uniq (x) := Subgraph.isPerfectMatching_iff.mp hm x
  choose g hg using fun x ↦ (uniq x).exists
  let f (x : V) := if h : x ∈ U then (g ⟨x,h⟩).val else x
  have val (x) (h : x ∈ U) : f x = (g ⟨x,h⟩).val := by simp [f,h]
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x hx
    rw [val x hx]
    exact (g _).property
  · intro x hx
    rw [val x hx,val _ (g _).property]
    have e : g (g ⟨x,hx⟩) = ⟨x,hx⟩ := (uniq _).unique (hg _) (hg _).symm
    exact congrArg Subtype.val e
  · intro x hx
    rw [val _ hx]
    exact (legit (M.adj_sub (hg ⟨x,hx⟩))).1
  · intro x hx
    rw [val _ hx]
    exact (legit (M.adj_sub (hg ⟨x,hx⟩))).2

namespace Halves

variable (p : Placement ℓ V) (hℓ : 0 < ℓ) (s : Bool) (j : Fin (steps ℓ))
abbrev left := p.zone (column s j.castSucc)
abbrev right := p.zone (column s j.succ)
abbrev both (t : Bool) := p.layer (step hℓ s (j,t))

lemma mem {x : V} {t : Bool} : x ∈ both p hℓ s j t ↔
    (x ∈ left p s j ∧ p.side x = t) ∨ (x ∈ right p s j ∧ p.side x ≠ t) := by
  unfold both step
  rw [p.layer_opposite]
  rfl

variable (f : ∀ t, Pairing (both p hℓ s j t) p.side E)

lemma fst (x : left p s j) : x.val ∈ both p hℓ s j (p.side x.val) :=
  (mem p hℓ s j).mpr (.inl ⟨x.property,rfl⟩)

lemma snd (y : right p s j) : y.val ∈ both p hℓ s j (!p.side y.val) :=
  (mem p hℓ s j).mpr (.inr ⟨y.property,by cases p.side y.val <;> decide⟩)

def forward (x : left p s j) : right p s j := by
  let t := p.side x.val
  have h := fst p hℓ s j x
  refine ⟨(f t).f x.val,?_⟩
  have c := (f t).cross _ h
  exact ((mem p hℓ s j).mp ((f t).closed _ h)).resolve_left (fun e ↦ c e.2.symm) |>.1

lemma opposite {x y : Bool} (h : x ≠ y) : (!y) = x ∧ (!x) = y := by
  cases x <;> cases y <;> simp_all

def backward (y : right p s j) : left p s j := by
  let t := !p.side y.val
  have h := snd p hℓ s j y
  refine ⟨(f t).f y.val,?_⟩
  have c := (f t).cross _ h
  refine ((mem p hℓ s j).mp ((f t).closed _ h)).resolve_right ?_ |>.1
  intro e
  apply e.2
  exact (opposite c).2.symm

def equiv : left p s j ≃ right p s j where
  toFun := forward p hℓ s j f
  invFun := backward p hℓ s j f
  left_inv x := by
    apply Subtype.ext
    have h := fst p hℓ s j x
    have e := (opposite ((f _).cross _ h)).1
    change (f (!(p.side ((f (p.side x.val)).f x.val)))).f _ = x.val
    rw [e]
    exact (f _).back _ h
  right_inv y := by
    apply Subtype.ext
    have h := snd p hℓ s j y
    have e := (opposite ((f _).cross _ h)).2
    change (f (p.side ((f (!p.side y.val)).f y.val))).f _ = y.val
    rw [← e]
    exact (f _).back _ h

lemma follows (x : left p s j) : E x.val ((equiv p hℓ s j f) x).val :=
  (f _).edge _ (fst p hℓ s j x)

end Halves
end VTHam.Columns
