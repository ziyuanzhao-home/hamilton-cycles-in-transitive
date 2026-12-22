import VTHam.Cuts.Windows
import VTHam.Cuts.Cells
import VTHam.Orbit.Theorem
import Mathlib.Data.Sym.Sym2

/-!
Realizing the two orientations of a matching edge. Given the permutation
system, the only extra hypothesis on a state is that the corresponding
matching turns back to its starting point.
-/
noncomputable section
open Set
open scoped Classical

namespace VTHam.Cuts
open Orbit

variable {X V C : Type*} {S : Orbit.System X C} {u : C → Bool}
  {a k L : ℕ}

structure Realization (S : Orbit.System X C) (u : C → Bool) (V : Type*) where
  A : Links S
  inverse : ∀ x, S.step u (A.D (S.step u x)) = A.D x
  atV : X → V
  inj : Function.Injective atV

namespace Realization
variable (P : Realization S u V)

def track : Track X (Sym2 V) where
  next := S.step u
  one := (S.step u).injective
  flip x := P.A.D (S.step u x)
  undo x := (congrArg P.A.D (P.inverse x)).trans (P.A.back x)
  back x := by
    change S.step u (P.A.D (S.step u (S.step u x))) = _
    rw [P.inverse]
  fixed x := by
    intro eq
    apply P.A.turn_ne u x
    exact (congrArg P.A.D eq).symm.trans (P.A.back _)
  step x := (P.A.free _).symm
  edge x := s(P.atV (P.A.D x),P.atV (S.step u x))
  mirror x := by rw [P.A.back, P.inverse, Sym2.eq_swap]
  identify x y eq := by
    rcases Sym2.eq_iff.mp eq with h | h
    · exact .inl ((S.step u).injective (P.inj h.2))
    · exact .inr ((P.A.back x).symm.trans (congrArg P.A.D (P.inj h.1)))

@[simp] theorem rev (x) : P.track.rev x = P.A.D x := P.inverse x

@[simp] theorem next (x) : P.track.next x = S.step u x := rfl

theorem edge (x) :
    P.track.edge x = s(P.atV (P.A.D x),P.atV (S.step u x)) := rfl

theorem long (h : Long S u a k) : P.track.Long k := h.period

theorem frequent {E : Type*} (f : E → Sym2 V) (dense : S.Dense L)
    (avail : ∀ x, S.ordinary (S.name x) → ∃ e, P.track.edge x = f e) :
    P.track.Frequent f L := by
  intro x
  obtain ⟨t,ht,h⟩ := dense (S.run_iterate u x L)
  exact ⟨t,ht,avail _ h⟩

theorem once {R : Set (Sym2 V)} {c : C} (h : Long S u a k)
    (gate : ¬S.ordinary c) (belongs : ∀ x, P.track.edge x ∈ R → S.name x = c) :
    ∀ x i j, i < k → j < k →
      P.track.edge (P.track.go x i) ∈ R → P.track.edge (P.track.go x j) ∈ R → i = j := by
  intro x
  have run : S.Follows u (P.track.go x) k := S.run_iterate u x k
  have sep (i j : ℕ) (lt : i < j) (hi : j < k)
      (ci : S.name (P.track.go x i) = c) (cj : S.name (P.track.go x j) = c) : False :=
    Orbit.System.Separated.gates h.separated run lt hi.le (by omega) (ci.symm ▸ gate) (ci.trans cj.symm)
  intro i j hi hj e f
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (sep i j lt hj (belongs _ e) (belongs _ f)).elim
  · exact eq
  · exact (sep j i gt hi (belongs _ f) (belongs _ e)).elim

end Realization
end VTHam.Cuts
