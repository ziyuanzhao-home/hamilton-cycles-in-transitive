import VTHam.Front.Doors
import VTHam.Columns.Halves

/-!
Use the two reference matchings between ordinary rows and the two
switch layers. Every ordinary edge is oriented from side false to
side true, irrespective of the setting on its cycle.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Front
open Cuts Columns

variable {V : Type} {k : ℕ} {A : Circuit V k} {Z₁ Z₂ U : Set V}
  {R : SimpleGraph V} {side : V → Bool}

def half (side : V → Bool) (U : Set V) (b : Bool) := U ∩ {v | side v = b}

structure References (R : SimpleGraph V) (U Z₁ Z₂ : Set V) (side : V → Bool) where
  left : Pairing (half side U false ∪ half side Z₁ true) side R.Adj
  right : Pairing (half side U true ∪ half side Z₂ false) side R.Adj
  dis : Disjoint U (Z₁ ∪ Z₂)

namespace References
variable (r : References R U Z₁ Z₂ side)

def first (x) := r.left.f x
def second (x) := r.right.f x

lemma start {x} (h : x ∈ half side U false) : r.first x ∈ Z₁ ∧ R.Adj x (r.first x) := by
  have m := r.left.closed _ (.inl h)
  have n := r.left.cross _ (.inl h)
  refine ⟨?_, r.left.edge _ (.inl h)⟩
  exact (m.resolve_left fun e ↦ n (Eq.trans h.2 (Eq.symm e.2))).1

lemma finish {x} (h : x ∈ half side U true) : r.second x ∈ Z₂ ∧ R.Adj x (r.second x) := by
  have m := r.right.closed _ (.inl h)
  have n := r.right.cross _ (.inl h)
  refine ⟨?_, r.right.edge _ (.inl h)⟩
  exact (m.resolve_left fun e ↦ n (Eq.trans h.2 (Eq.symm e.2))).1

end References

structure Eligible (A : Circuit V k) (U : Set V) (side : V → Bool) : Prop where
  subset : ∀ x, A.choice.ordinary (A.choice.label x) → A.v x ∈ U
  cross : ∀ x, A.choice.ordinary (A.choice.label x) →
    side (A.v x) ≠ side (A.v (A.choice.F A.w x))

abbrev Sources (A : Circuit V k) (side : V → Bool) :=
  {x : A.X // A.choice.ordinary (A.choice.label x) ∧ side (A.v x) = false}

namespace Eligible
variable (h : Eligible A U side)

def orient (h : Eligible A U side) : Orient A.O (Sources A side) where
  x i := A.v i.val
  y i := A.v (A.choice.F A.w i.val)
  left := A.paths.one.comp Subtype.val_injective
  right := A.paths.one.comp ((A.choice.back A.w).injective.comp Subtype.val_injective)
  cross i j := by
    intro eq
    exact h.cross j.val j.property.1 (j.property.2.trans (i.property.2.symm.trans (congrArg side eq)))
  has i := A.marks.edge _

lemma first (i) : h.orient.x i ∈ half side U false :=
  ⟨h.subset _ i.property.1,i.property.2⟩

lemma second (i) : h.orient.y i ∈ half side U true := by
  have ok := h.cross _ i.property.1
  refine ⟨h.subset (A.choice.F A.w i.val) (by rw [A.choice.same]; exact i.property.1),?_⟩
  exact Bool.eq_true_of_not_eq_false (fun e ↦ ok (i.property.2.trans e.symm))

def starts (r : References R U Z₁ Z₂ side) : Starts h.orient R Z₁ Z₂ where
  left i := r.first (h.orient.x i)
  right i := r.second (h.orient.y i)
  inj₁ := by
    intro i j e
    apply h.orient.left
    exact (r.left.back _ (.inl (h.first i))).symm.trans
      ((congrArg r.left.f e).trans (r.left.back _ (.inl (h.first j))))
  inj₂ := by
    intro i j e
    apply h.orient.right
    exact (r.right.back _ (.inl (h.second i))).symm.trans
      ((congrArg r.right.f e).trans (r.right.back _ (.inl (h.second j))))
  in₁ i := (r.start (h.first i)).1
  in₂ i := (r.finish (h.second i)).1
  out₁ i := Set.disjoint_left.mp r.dis (h.first i).1
  out₂ i := Set.disjoint_left.mp r.dis (h.second i).1
  edge₁ i := (r.start (h.first i)).2
  edge₂ i := (r.finish (h.second i)).2

lemma freq : A.track.Frequent h.orient.key A.port.cap := by
  apply A.freq
  intro x hx
  by_cases he : side (A.v x) = false
  · exact ⟨⟨x,hx,he⟩,rfl⟩
  · have e : side (A.v (A.choice.F A.w x)) = false := by
      have c := h.cross x hx
      cases i : side (A.v x) <;> cases j : side (A.v (A.choice.F A.w x)) <;> simp_all
    refine ⟨⟨A.choice.F A.w x,by rw [A.choice.same]; exact hx,e⟩,?_⟩
    change _ = s(A.v (A.choice.F A.w x), A.v (A.choice.F A.w (A.choice.F A.w x)))
    rw [A.choice.back]
    exact Sym2.eq_swap

lemma ordinary {I : Type} (cut : I → Sources A side) : Ordinary A (h.orient.cut cut) := by
  rintro x y ⟨i,e⟩
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(cut i).val,(cut i).property.1,rfl,rfl⟩
  · refine ⟨A.choice.F A.w (cut i).val,?_,rfl,?_⟩
    · rw [A.choice.same]
      exact (cut i).property.1
    · rw [A.choice.back]
      rfl

end Eligible
end VTHam.Front
