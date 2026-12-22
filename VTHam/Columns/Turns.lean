import VTHam.Columns.Mate
import VTHam.Cuts.Projection

/-!
The ordinary and fixed matching edges at the ends of the links.
A fixed matching always takes the route to a strictly later port.
-/
noncomputable section
open Set
open scoped Classical
namespace VTHam.Columns
open Orbit Cuts

variable {X C P V : Type*}

structure Turns (X C : Type*) where
  label : X → C
  ordinary : C → Prop
  F : (C → Bool) → X → X
  back : ∀ w, Function.Involutive (F w)
  free : ∀ w x, F w x ≠ x
  same : ∀ w x, label (F w x) = label x
  bit : ∀ w z x, F w x = F z x ↔ (ordinary (label x) → w (label x) = z (label x))

namespace Turns
variable (B : Turns X C) (A : Ports P X)

def move (w : C → Bool) : Equiv.Perm X where
  toFun x := B.F w (A.mate x)
  invFun x := A.mate (B.F w x)
  left_inv x := (congrArg A.mate (B.back w (A.mate x))).trans (A.mate_back x)
  right_inv x := (congrArg (B.F w) (A.mate_back (B.F w x))).trans (B.back w x)

def system : Orbit.System X C where
  name x := B.label (A.mate x)
  ordinary := B.ordinary
  step := B.move A
  bit w z x := B.bit w z (A.mate x)

def links : Links (B.system A) where
  D := A.mate
  back := A.mate_back
  free := A.mate_free
  label := B.label
  label_start _ := rfl
  label_end w x := B.same w (A.mate x)
  turn_ne w x := (B.free w (A.mate x)).symm

theorem move_back (w) (x) : B.move A w (A.mate (B.move A w x)) = A.mate x := by
  change B.F w (A.mate (A.mate (B.F w (A.mate x)))) = _
  rw [A.mate_back,B.back]

def realize (w : C → Bool) {v : X → V} (inj : Function.Injective v) :
    Realization (B.system A) w V :=
  ⟨B.links A,B.move_back A w,v,inj⟩

/-- After an A-pair we continue in the same direction through the
column table. In the second table this condition is empty. -/
def Rising : Prop :=
  ∀ w x, ¬ B.ordinary (B.label x) →
    A.rank (A.rail (A.enter x)) < A.rank (A.enter (B.F w x))

theorem dense (h : B.Rising A) : (B.system A).Dense A.cap := by
  intro w x run
  by_contra! bad
  have grow (t) (ht : t < A.cap) : A.rank (A.enter (x t)) < A.rank (A.enter (x (t+1))) := by
    rw [← run _ ht]
    exact (A.route (x t)).le.trans_lt (h w _ (bad t ht))
  have lower (t : ℕ) (ht : t ≤ A.cap) : t ≤ A.rank (A.enter (x t)) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih => exact (ih (by omega)).trans_lt (grow t ht)
  exact (A.bound _).not_ge (lower _ le_rfl)

theorem name_size [Finite X] (c : C) :
    {x | (B.system A).name x = c}.ncard ≤ {x | B.label x = c}.ncard := by
  have sub : A.mate '' {x | (B.system A).name x = c} ⊆ {x | B.label x = c} := by
    rintro _ ⟨_,h,rfl⟩
    exact h
  have le := Set.ncard_le_ncard sub
  rwa [Set.ncard_image_of_injective _ A.mate_back.injective] at le

end Turns
end VTHam.Columns
