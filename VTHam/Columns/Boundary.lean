import VTHam.Columns.Inputs

/-!
The two ends of each row determine the involution on the preassigned
ports. The labels used by that row are charged to its left end.
-/
noncomputable section
open SimpleGraph Set
open scoped Classical
namespace VTHam.Columns.Grid
open Records

variable {V R W P : Type*} {d : ℕ} {g : Grid R V d}
  {N : Network V W} {live : W → Bool} {p : P → V} {D : OrderData P}

structure Boundary (g : Grid R V d) (D : OrderData P) (p : P → V) where
  e : (R × Bool) ≃ P
  left : ∀ r, p (e (r,false)) = g.pos r 0
  right : ∀ r, p (e (r,true)) = g.pos r d
  balance : ∀ r, D.rank (e (r,false)) + D.rank (e (r,true)) + 1 = D.cap

namespace Boundary
variable (b : Boundary g D p)
def other (i : P) : P := b.e ((b.e.symm i).1, !(b.e.symm i).2)

@[simp] lemma swap (r : R) (side : Bool) : b.other (b.e (r,side)) = b.e (r,!side) := by
  simp [other]

include b in
lemma ends : Set.range p = g.tips := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨⟨r,t⟩,rfl⟩ := b.e.surjective i
    cases t
    · exact ⟨r,.inl (b.left r)⟩
    · exact ⟨r,.inr (b.right r)⟩
  · rintro ⟨r,e|e⟩
    · exact ⟨b.e (r,false),(b.left _).trans e.symm⟩
    · exact ⟨b.e (r,true),(b.right _).trans e.symm⟩

lemma run (i) : g.line.Reachable (p i) (p (b.other i)) := by
  obtain ⟨⟨r,t⟩,rfl⟩ := b.e.surjective i
  cases t <;> simp only [swap,Bool.not_false,Bool.not_true,b.left,b.right]
  · exact g.reachable r le_rfl
  · exact (g.reachable r le_rfl).symm

def straight (b : Boundary g D p) [Finite W] (h : g.Labelled N live) : Straight D p N live d g.line g.area where
  rail := b.other
  back := by
    intro i
    obtain ⟨⟨r,t⟩,rfl⟩ := b.e.surjective i
    simp
  free := by
    intro i
    obtain ⟨⟨r,t⟩,rfl⟩ := b.e.surjective i
    cases t <;> simp
  balance := by
    intro i
    obtain ⟨⟨r,t⟩,rfl⟩ := b.e.surjective i
    have := b.balance r
    cases t <;> simp only [swap, Bool.not_false,Bool.not_true] <;> omega
  slot := g.slot N (fun r ↦ b.e (r,false))
  pieces := by
    intro i
    obtain ⟨⟨r,t⟩,rfl⟩ := b.e.surjective i
    obtain ⟨T,trace,size,assigned⟩ := h.full r (fun r ↦ b.e (r,false))
    cases t <;> simp only [swap, Bool.not_false,Bool.not_true,b.left,b.right]
    · exact ⟨T,trace,size,fun w hw ↦ ⟨(assigned w hw).1,.inl (assigned w hw).2⟩⟩
    · exact ⟨T,trace.reverse (by simp),size,
        fun w hw ↦ ⟨(assigned w hw).1,.inr (assigned w hw).2⟩⟩
  segments := by rw [b.ends]; exact g.segments
  run := b.run
  independent := by
    have tip (i) : p i ∈ g.tips := b.ends ▸ (Set.mem_range_self i)
    exact fun i j ↦ g.independent (tip i) (tip j)

end Boundary
end VTHam.Columns.Grid
